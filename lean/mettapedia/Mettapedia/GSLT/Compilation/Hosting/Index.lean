module

public import Mettapedia.GSLT.Compilation.Hosting.BagInterchange
public import Mettapedia.GSLT.Compilation.Hosting.DemandSaturation
public import Mettapedia.GSLT.Compilation.Hosting.Binders
public import Mettapedia.GSLT.Compilation.Hosting.DemandRoute
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContextsControls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Derivations
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.LoopChecking
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ProductiveCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CertificateCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.DescentLimits
public import Mettapedia.GSLT.Compilation.Hosting.Premises.BoundedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.NestedPerRule
public import Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
public import Mettapedia.GSLT.Compilation.ScopedStepInference
public import Mettapedia.GSLT.Compilation.Hosting.Queries
public import Mettapedia.GSLT.Compilation.Hosting.ReadOnly
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Measures
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Boundaries
public import Mettapedia.GSLT.Compilation.Hosting.Replication.Unfolding
public import Mettapedia.GSLT.Compilation.Hosting.Limits
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correctness
public import Mettapedia.GSLT.Compilation.Hosting.Soup.GenericMeasures
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagLaws
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Necessity
public import Mettapedia.GSLT.Compilation.Hosting.Soup.HeatingControl
public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSLanguage
public import Mettapedia.GSLT.Compilation.Hosting.Soup.SharedUnknown
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RewritingModulo
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoReadBack
public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSAdmissible
public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnInstances
public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSGrammar
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPotential
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPairingCriterion
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundControls
public import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
public import Mettapedia.GSLT.Compilation.EvaluationMixedRuns
public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicMust
public import Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
public import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
public import Mettapedia.GSLT.Compilation.EvaluationWireCodeProposal
public import Mettapedia.GSLT.Compilation.EvaluationScopedRootCommit
public import Mettapedia.GSLT.Compilation.EvaluationCompoundRoot
public import Mettapedia.GSLT.Compilation.EvaluationCompoundUse
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCoverage
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSingleRaw
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedTrace
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameAgreement
public import Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot
public import Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchangeControls
public import Mettapedia.Machines.NativeCallDeliveryAudit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Singletons

/-!
# The index of hostings, one entry per source class

Read this module before proposing a compiler, a lowering or a placement of a language on a step.

Each source class (`SourceClass`) has an entry type (`SourceClass.Entry`), a structure whose fields are theorems: the
hosting, the measures of `Hosting.Measures` it meets, the state structure of the class, and, for a target that is the
step of a program at one frame, the point of that step on the axes of the family of steps (`AxisPoint`). The entries are
`flatRoot`, `bag`, `queries`, `binders`, `restriction`, `nestedSoups`, `replication`, `readOnly`, `evaluationContexts`,
`premises` and `structuralCongruence`, given by `entry`. The limits of structural hosting, what a computable hosting
decides and which hypotheses each limit needs, are `limits`. The demand route (`demand`, a `DemandEntry`) hosts in
the may sense every presentation the uniform compiler accepts, at contexts with no variable of a collection type; no
weak correspondence relates a term without infinite runs to a state at its row (`DemandEntry.notWeak`). Its clause rules
never quiesce on the bag store (`DemandEntry.bagNeverQuiesces`); on the set store they reach the same rows, and a
terminal state holds exactly the derived answers (`DemandEntry.saturates`). The route rule by rule (`perRule`, a
`PerRuleEntry`) hosts in the may sense every presentation the compiler accepts by the run that hosts each rule's clause
at the current term: a rule that asks no question moves in one firing, and where no rule applies an equation-free run is
quiet. An equation-free presentation whose compiled clauses ask nothing is hosted strictly (`PerRuleEntry.sorted`).
First-order rules with relation queries and freshness conditions as their only premises ask nothing
(`PerRuleEntry.firstOrder`), and so do some rules with binders (`PerRuleEntry.beyondFirstOrder`); every presentation
that the flat root compiler accepts has first-order rules (`PerRuleEntry.rootFirstOrder`). The entry of premises
(`premises`, a `PremisesEntry`) runs the same rules on the set store, which holds each atom once: the start of a clause
fires once per instance, every accepted presentation whose least closures are finite at the images of its sorted terms
is hosted (`PremisesEntry.hosting`), and for terms with no infinite run the finite closures at the images are exactly
the condition (`PremisesEntry.exact`). The closure at an image is read from the clauses and their least model: it is
the term's tables, the calls from the term, the instances of the clauses rooted at it after each goal, and their answers
(`PremisesEntry.tables`), so the condition is finitely many of each (`PremisesEntry.tabling`). The instances stay in the
store after their answers (`PremisesEntry.residue`). The route through the emitted evaluator (`evaluator`, an
`EvaluatorEntry`) records, for presentations with an evaluation declaration whose constructors are ordinary or bind one
name, what the emitted module and its derived evaluator preserve, each theorem with its class and observation:
reachability with readback, values and inevitability on the module's reference step; inevitability over the commit
executions on the transform step; and, for the evaluator's reflected code, the separation of stored equations from rule
atoms, the order and multiplicity of the reflected entries, and the authority under which a reflected firing happens.
For guarded evaluation with closed premises it records that the target step agrees with the source controller at each
declared visit of an emitted frame, on entry and on resumption, and that an installed root returns the source's proof
occurrences in declaration order, with their multiplicity: the proofs of a body's alternatives.
`ScopedPremiseCorrespondence.compile_correct` relates finite call derivations to the original source witness.
It covers relation reads, quantified premises, and scoped step premises with tree-shaped replies, including premises
whose requests grow. The walk records the precise tuple and matching choice at a relation read.
`ScopedPremiseCorrespondence.returns_iff_authored` carries the same source witnesses through inferred capture
declarations. `ScopedStepInference.Authored.choice_iff` characterizes a typed call-closure firing by the shared assignment to
its written endpoints and by its ordered premise citations. `FiringClosure.walk_iff_firing_closure` relates finite
call walks to the least closure of such firings in a fixed entry world.
`CallTableReplay.expands_iff` reads the finite source histories from the completed table's ordered alternatives.
`CallTableReplay.countAt_eq_length` counts these histories by rule alternatives and premise ports at each depth.
`Tabling.ReplyCursor.resume_after_publication` keeps the replies owed to a paused consumer in order as the table grows.
A scoped rule at one live root (`scopedRoot`, a `ScopedRootEntry`) is a second path of that route, for one step: on
any binding signature, a declaration whose one metavariable has its body captured once and used once beneath a
destination context, read at a proper port, issues exactly its source contractions, and each issued clause fires at the
root. A hand-specified guest schema instantiates it, and the directional compiler's refusal of a constructed use is a
separate control. Reading such declarations from `.module` sources is not covered.
The delivery of an original native return (`nativeDelivery`, a `NativeDeliveryEntry`) is kept apart from those proofs:
an observer that compares the receipt at issue with the receipt at acceptance gives only the verdicts of the full
receipt book, and an accepted delivery reads the branch it was issued on. Acceptance is not evidence that the
alternatives of a call are exhausted, and no entry claims exhaustion after a cut.
To add a class, add it to `SourceClass`, define its entry structure here, give its case of `SourceClass.Entry`, and give
its entry in `entry`; do not add a placement beside the index.

The hostings are theorems about the steps they target, not definitions of a calculus. The `hosting` of the flat root,
bag and query entries targets the step of a program at one frame (`RuleSyntax.step` over rows with unknowns:
`ComputedConditions.programSystem`, which is `Machines.stepSystem` by `stepSystem_eq`), and their `rows` the rewriting
or evaluation of rows that this step lifts (`Machines.rewriting`, `ComputedConditions.relationEvaluation`); the
interchange of the bag entry is on the ground first-order step (`AnnotatedRuns.firstOrder`). The binder entry covers one
calculus, context-indexed lambda reduction, and targets another step: the contextual guarded step restricted to one rule
per context (`LambdaExecution.Transition`). The restriction entry targets the first-order step over atoms with the
ledger of issued names (`NamesOnTheStep.withLedger`), a layer that leaves the step unchanged; it has no axis point
either. The replication entry targets the same step with replicated communication added, which reads the replicated
input and takes the output. The nested-soups entry targets the step of the store of nested worlds under the rules of
mobile ambients (`Nested.Ambients.target`), which fires at one world of a tree of worlds, takes worlds whole, and issues
names from one ledger for the whole tree; it has no axis point either. The read-only entry targets the set-store step
(`SetStoreSyntax.DisciplinedStep`), whose states hold each fact once. The set-store step has an axis of its own: whether
a firing whose result is the state is a step when it takes a fact (`SetStore.Stuttering`). Read-only rules take nothing,
so the entry is at both points (`ReadOnlyEntry.stuttering`). The evaluation-contexts entry targets the addressed step
(`RuleDomains.Fires`) followed by settling, which reads the knowledge of a firing at its solutions
(`EvaluationContexts.SettledStep`); settling is a relation defined with the hosting, not an operation of the step. The
premises entry targets the set-store step of the program at the graph of the relations, at the point where such a firing
is a step (`ComputedConditions.setStoreSystem`), which a term that moves to itself needs
(`PremisesEntry.selfLoopHosted`, `PremisesEntry.selfLoopStuck`). Its `rows` are the set store of the rows that this step
lifts (`ComputedConditions.setEvaluation`), a firing on the bag that holds each atom once whose result is read as a set;
on rules that take nothing it is the closure step (`PremisesEntry.readOnly`). The structural-congruence entry targets
the step of the program compiled from a soup presentation, over contextual terms with knowledge (`Soup.soupTarget`), and
has no axis point. A hosting on another step gets entries of its own, related to these by theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Index

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.Binding (Ctx)
open Mettapedia.OSLF.Binding.LambdaContextualRung (sig)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence MayHosting)
open NamesOnTheStep (Expr)
open NamesOnTheStep.IssuingControls (ground Conf)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations programSystem RuleWithCondition relationEvaluation Condition specialized
  rows relationGraph)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation (Clause Moded Moves AtRow runRules current bagSystem)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)
open RootRewritesOnTheStep (encode)
open BagRewritesOnTheStep (BagStep)
open Mettapedia.GSLT.Compilation.Hosting.DemandRun (runProgram AtRowState)

/-! ## The point of the target step -/

/-- **The point of the step of a program at one frame on the axes of the family of steps**, as theorems about it. Two
coordinates are by its definition: checks are asked at the knowledge with the firing's tells (`Firing.Admits`; the
other reading is `JointFirings.AskTiming`), and a state is one store (several are `RuleSyntax.Worlds`). -/
structure AxisPoint (P : Program (OneFrame.Terms Tm)) : Prop where
  /-- **One match per firing**: the successors of a state are the results of the admitted bags of one member of the
  step whose firings are bags of matches (`JointFirings.bagStep`). -/
  oneMatch : ∀ s s' : SState ℕ, (programSystem ℕ P).Step s s' ↔
    ∃ f : JointFirings.Bag ℕ E P s.frame, f.members.length = 1 ∧ (JointFirings.bagStep X ℕ E P).Admits f ∧
      f.result X s = s'
  /-- **A bag store**: every bag of rows, with its repetitions, is read off some state (a store that is a set is
  `RuleSyntax.SetStore`). -/
  bagStore : ∀ bag : Multiset Expr, ∃ s : SState ℕ, ReadsBag s bag

theorem axisPoint (P : Program (OneFrame.Terms Tm)) : AxisPoint P :=
  ⟨fun s s' => JointFirings.succ_iff_single X ℕ E P s s', exists_reads⟩

/-- **The two names of the step of a program at one frame are one system.** -/
theorem stepSystem_eq (rules : List SRule) :
    stepSystem ℕ rules = programSystem ℕ (RuleSyntax.Program.ofList rules) := rfl

/-! ## The source classes -/

/-- **The source classes**: kinds of source presentation, each with the state structure its hostings should have. -/
inductive SourceClass
  /-- Premise-free first-order rewrites at the root, without equations. -/
  | flatRoot
  /-- Rewrites between bags of first-order members, without equations. -/
  | bag
  /-- Rules that only read and make, run to saturation: Datalog, propagation. -/
  | readOnly
  /-- Structural congruence: parallel composition modulo its laws, and further equations. -/
  | structuralCongruence
  /-- Reduction in evaluation contexts. -/
  | evaluationContexts
  /-- Binders and substitution. -/
  | binders
  /-- Restriction of names. -/
  | restriction
  /-- Soups nested in located terms: ambients, nested nets. -/
  | nestedSoups
  /-- Replication and recursive definitions. -/
  | replication
  /-- Rewrites with step premises. -/
  | premises
  /-- Rewrites whose premises query relations. -/
  | queries
  deriving DecidableEq, Repr

/-! ## The entries -/

/-- **The entry of flat root rewriting.** A configuration is one row; the hosting is a strict weak correspondence from
the language's reduction to the step of its root program, the lift of one to rewriting of rows. -/
structure FlatRootEntry : Type 1 where
  /-- The hosting on rewriting of rows. -/
  rows : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)},
    RootRewritesOnTheStep.compile language = .ok schemas →
      WeakCorrespondence (RootRewritesOnTheStep.sourceSystem relEnv language) (rewriting (rootRules schemas))
  /-- The hosting on the step of the program at one frame. -/
  hosting : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)},
    RootRewritesOnTheStep.compile language = .ok schemas →
      WeakCorrespondence (RootRewritesOnTheStep.sourceSystem relEnv language) (stepSystem ℕ (rootRules schemas))
  /-- **Strict**: one firing for one source step. -/
  strict : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas), Strict (hosting relEnv compiled)
  /-- **State structure**: a term is hosted by the states that read as its one row. -/
  state : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) {a : Pattern} {s : SState ℕ},
      (hosting relEnv compiled).related a s ↔ ReadsBag s {encode a}
  /-- **Footprint**: every admitted firing at a hosting state uses the whole configuration, one row. -/
  wholeFootprint : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) {a : Pattern} {s : SState ℕ},
      (hosting relEnv compiled).related a s → ∀ g : Firing ℕ E (RuleSyntax.Program.ofList (rootRules schemas)) s.frame,
        (schematicStep ℕ (rootRules schemas)).Admits (s := s) g →
          Hosting.footprint (schematicStep ℕ (rootRules schemas)).toStep g = s.present ∧ s.present.card = 1
  /-- **No residue**, on rows. -/
  noResidue : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : RootRewritesOnTheStep.compile language = .ok schemas) {a : Pattern} {M : Multiset Expr},
      (rows relEnv compiled).related a M →
        ¬ HoldsResidue (rows relEnv compiled).related (fun x y : Multiset Expr => x < y) a M
  /-- **Equations are refused** by the compiler. -/
  equationsRefused : ∀ {language : LanguageDef.Source}, language.equations ≠ [] →
    RootRewritesOnTheStep.compile language = .error .staticEquations
  /-- **On the sorted source**: where the uniform compiler accepts the same presentation and it is equation-free, the
  hosting restricts to a strict weak correspondence from the object terms with the moves of the sorted GSLT. -/
  sorted : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type},
    ModuleProgram.compileAt library m type supply policy = .ok out →
      out.entry.language.eraseBinderMetadata.isEquationFree = true → ∀ (env : RelationEnv),
        out.entry.SortedRows env → ∀ {bound : List TypeExpr},
          bound ∈ collectionFreeContexts FreeTypeContext.empty → ∀ {schemas : List (Tm × Tm)},
            RootRewritesOnTheStep.compile out.entry.language.eraseBinderMetadata = .ok schemas →
              ∃ C : WeakCorrespondence
                  (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
                    (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
                  (stepSystem ℕ (rootRules schemas)),
                Strict C ∧ ∀ s state, C.related s state ↔ ReadsBag state {encode s.1}
  /-- **Axis point** of the target step. -/
  axis : ∀ schemas : List (Tm × Tm), AxisPoint (RuleSyntax.Program.ofList (rootRules schemas))

/-- **The entry of bag rewriting.** A member is one row and the rest of the bag is the frame of a firing; the hosting
is a strict weak correspondence from the language's reduction on multisets of members to the step of its program. -/
structure BagEntry : Type 1 where
  /-- The hosting on rewriting of rows. -/
  rows : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule},
    BagRewritesOnTheStep.compile language = .ok program →
      WeakCorrespondence (BagRewritesOnTheStep.sourceSystem relEnv language) (rewriting program)
  /-- The hosting on the step of the program at one frame. -/
  hosting : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule},
    BagRewritesOnTheStep.compile language = .ok program →
      WeakCorrespondence (BagRewritesOnTheStep.sourceSystem relEnv language) (stepSystem ℕ program)
  /-- **Strict**: one firing for one source step. -/
  strict : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule}
    (compiled : BagRewritesOnTheStep.compile language = .ok program), Strict (hosting relEnv compiled)
  /-- **State structure**: a bag of members is hosted by the states that read as the bag of their rows. -/
  state : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule}
    (compiled : BagRewritesOnTheStep.compile language = .ok program) {a : Multiset Pattern} {s : SState ℕ},
      (hosting relEnv compiled).related a s ↔ ReadsBag s (a.map encode)
  /-- **Parallel composition is union** of composable states. -/
  union : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule}
    (compiled : BagRewritesOnTheStep.compile language = .ok program),
      ParallelIsUnion (fun (a : Multiset Pattern) (s : SState ℕ) => (hosting relEnv compiled).related a s)
        (fun a a' => a + a') Scope.beside Bag.Composable
  /-- **Footprint**: the rows of the matched members; the rest of the bag is the frame. -/
  matchedFootprint : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule}
    (compiled : BagRewritesOnTheStep.compile language = .ok program) {a : Multiset Pattern} {s : SState ℕ},
      (hosting relEnv compiled).related a s → ∀ (g : Firing ℕ E (RuleSyntax.Program.ofList program) s.frame)
        (admitted : (schematicStep ℕ program).Admits (s := s) g),
        ∃ rows : ℕ → Expr, Reads s rows ∧ s.present.val.map rows = a.map encode ∧
          ∃ matched made rest : Multiset Pattern, a = matched + rest ∧
            (Hosting.footprint (schematicStep ℕ program).toStep g).val.map rows = matched.map encode ∧
            BagStep relEnv language a (made + rest) ∧
            (hosting relEnv compiled).related (made + rest) ((schematicStep ℕ program).result g admitted)
  /-- **No residue**, on rows. -/
  noResidue : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule}
    (compiled : BagRewritesOnTheStep.compile language = .ok program) {a : Multiset Pattern} {M : Multiset Expr},
      (rows relEnv compiled).related a M →
        ¬ HoldsResidue (rows relEnv compiled).related (fun x y : Multiset Expr => x < y) a M
  /-- **Interchange preserved**: independent source steps are completed by independent firings on the ground
  first-order step. -/
  interchange : ∀ (relEnv : RelationEnv) {language : LanguageDef.Source} {program : List SRule},
    BagRewritesOnTheStep.compile language = .ok program → ∀ {a b b' : Multiset Pattern},
      BagInterchange.IndependentSteps relEnv language a b b' → ∀ {C : Conf}, BagInterchange.Hosts a C →
        PreservesInterchange (AnnotatedRuns.firstOrder ground Prod.fst).toStep BagInterchange.Hosts
          (AnnotatedRuns.firstOrderTransport ground Prod.fst) b b' C
  /-- **Separation**: a hosting that reads every source state as one row, as the root hosting does, is a
  parallel-is-union hosting for no composition. -/
  rootNotUniform : ∀ {S : Type} [Nonempty S] (code : S → Expr) (par : S → S → S),
    ¬ ParallelIsUnion (Bag.OneRow code) par Scope.beside Bag.Composable
  /-- **Axis point** of the target step. -/
  axis : ∀ program : List SRule, AxisPoint (RuleSyntax.Program.ofList program)

/-- **The entry of rewriting with query premises.** A configuration is one row, and the premises are answered at the
graph of the relations, not read from the state. The hosting is a strict weak correspondence from the language's
reduction, on a carrier of data closed under its steps, to the step of the compiled program at that graph; it lifts one
to the evaluation of the compiled rules at the relations. -/
structure QueryEntry : Type 1 where
  /-- The hosting on the evaluation of the compiled rules at the relations. -/
  rows : ∀ {relEnv : RelationEnv} {language : LanguageDef.Source} {inputs : String → ℕ → Bool}
    {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop},
    QueryPremises.Moded relEnv language inputs → DataRows relEnv language →
      QueryRulesOnTheStep.DataCarrier relEnv language carrier →
        QueryRulesOnTheStep.compile inputs language = .ok program →
          WeakCorrespondence (RootRewritesOnTheStep.sourceSystem relEnv language)
            (relationEvaluation (QueryRulesOnTheStep.relations relEnv language) {ρ | ρ ∈ program})
  /-- The hosting on the step of the program at the graph, at one frame. -/
  hosting : ∀ (O : Type) [DecidableEq O] [Infinite O] {relEnv : RelationEnv} {language : LanguageDef.Source}
    {inputs : String → ℕ → Bool} {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop},
    QueryPremises.Moded relEnv language inputs → DataRows relEnv language →
      QueryRulesOnTheStep.DataCarrier relEnv language carrier →
        QueryRulesOnTheStep.compile inputs language = .ok program →
          WeakCorrespondence (RootRewritesOnTheStep.sourceSystem relEnv language)
            (programSystem O (Queries.graphProgram relEnv language program))
  /-- **Strict**: one firing for one source step. -/
  strict : ∀ (O : Type) [DecidableEq O] [Infinite O] {relEnv : RelationEnv} {language : LanguageDef.Source}
    {inputs : String → ℕ → Bool} {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}
    (moded : QueryPremises.Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : QueryRulesOnTheStep.DataCarrier relEnv language carrier)
    (compiled : QueryRulesOnTheStep.compile inputs language = .ok program),
      Strict (hosting O moded dataRows carried compiled)
  /-- **State structure**: a term of the carrier is hosted by the states that read as its one row. -/
  state : ∀ (O : Type) [DecidableEq O] [Infinite O] {relEnv : RelationEnv} {language : LanguageDef.Source}
    {inputs : String → ℕ → Bool} {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}
    (moded : QueryPremises.Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : QueryRulesOnTheStep.DataCarrier relEnv language carrier)
    (compiled : QueryRulesOnTheStep.compile inputs language = .ok program) {a : Pattern} {s : SState O},
      (hosting O moded dataRows carried compiled).related a s ↔ carrier a ∧ ReadsBag s {encode a}
  /-- **The relation is the one of the existing correspondence** (`QueryRulesOnTheStep.stepCorrespondence`). -/
  existing : ∀ (O : Type) [DecidableEq O] [Infinite O] {relEnv : RelationEnv} {language : LanguageDef.Source}
    {inputs : String → ℕ → Bool} {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}
    (moded : QueryPremises.Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : QueryRulesOnTheStep.DataCarrier relEnv language carrier)
    (compiled : QueryRulesOnTheStep.compile inputs language = .ok program) {a : Pattern} {s : SState O},
      (hosting O moded dataRows carried compiled).related a s ↔
        (QueryRulesOnTheStep.stepCorrespondence (O := O) moded dataRows carried compiled).related a s
  /-- **Footprint**: every admitted firing at a hosting state uses the whole configuration, one row. -/
  wholeFootprint : ∀ (O : Type) [DecidableEq O] [Infinite O] {relEnv : RelationEnv} {language : LanguageDef.Source}
    {inputs : String → ℕ → Bool} {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}
    (moded : QueryPremises.Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : QueryRulesOnTheStep.DataCarrier relEnv language carrier)
    (compiled : QueryRulesOnTheStep.compile inputs language = .ok program) {a : Pattern} {s : SState O},
      (hosting O moded dataRows carried compiled).related a s →
        ∀ g : Firing O E (Queries.graphProgram relEnv language program) s.frame,
          (step X O E (Queries.graphProgram relEnv language program)).Admits (s := s) g →
            Hosting.footprint (step X O E (Queries.graphProgram relEnv language program)).toStep g = s.present ∧
              s.present.card = 1
  /-- **No residue**, on rows. -/
  noResidue : ∀ {relEnv : RelationEnv} {language : LanguageDef.Source} {inputs : String → ℕ → Bool}
    {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}
    (moded : QueryPremises.Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : QueryRulesOnTheStep.DataCarrier relEnv language carrier)
    (compiled : QueryRulesOnTheStep.compile inputs language = .ok program) {a : Pattern} {M : Multiset Expr},
      (rows moded dataRows carried compiled).related a M →
        ¬ HoldsResidue (rows moded dataRows carried compiled).related (fun x y : Multiset Expr => x < y) a M
  /-- **Equations are refused** by the compiler. -/
  equationsRefused : ∀ {inputs : String → ℕ → Bool} {language : LanguageDef.Source}, language.equations ≠ [] →
    QueryRulesOnTheStep.compile inputs language = .error .staticEquations
  /-- **Axis point** of the target step. -/
  axis : ∀ (relEnv : RelationEnv) (language : LanguageDef.Source) (program : List (RuleWithCondition ℕ Tm)),
    AxisPoint (Queries.graphProgram relEnv language program)

/-- **The entry of binders and substitution.** It covers one calculus, context-indexed lambda reduction
(`LambdaContextualRung`: beta and the congruences, under binders too), not every language with binders. A state is a
retained endpoint of the contextual execution with its equations; the hosting is a strict weak correspondence from the
reduction at a context to the transitions of these states, observing a state as the term it represents. The target is
the contextual guarded step restricted to one rule per context (`LambdaExecution.Transition`), not the step of a
program at one frame, so the entry has no axis point. -/
structure BinderEntry : Type 1 where
  /-- The hosting on the transitions of retained contextual states. -/
  hosting : ∀ Γ : Ctx sig, WeakCorrespondence (Binders.source Γ) (Binders.target Γ)
  /-- **Strict**: one transition for one source step. -/
  strict : ∀ Γ : Ctx sig, Strict (hosting Γ)
  /-- **State structure**: a term is hosted by the states that represent it. -/
  state : ∀ (Γ : Ctx sig) {a : (Binders.source Γ).Term} {s : LambdaExecution.State Γ},
    (hosting Γ).related a s ↔ LambdaExecution.Represents s a
  /-- **Every term is hosted**, by its initial state. -/
  initial : ∀ (Γ : Ctx sig) (a : (Binders.source Γ).Term), (hosting Γ).related a (LambdaExecution.initial a)
  /-- **Knowledge grows**: each transition from a hosting state adds one equation and advances the current
  occurrence. -/
  growth : ∀ (Γ : Ctx sig) {a : (Binders.source Γ).Term} {s s' : LambdaExecution.State Γ},
    (hosting Γ).related a s → LambdaExecution.Transition s s' →
      s'.1.inventory.configuration.equations.length = s.1.inventory.configuration.equations.length + 1 ∧
        s'.2 = s.2 + 1

/-- **The entry of restriction.** A restricted name is issued from a ledger, a layer over the first-order step over
atoms that leaves the step unchanged. Atoms are processes. Splitting, clearing and issuing are silent and lower the
unheated structure of the atoms; a communication is observed. The source is the named π-calculus without
replication, modulo structural congruence. -/
structure RestrictionEntry : Type 1 where
  /-- The hosting on the store with its ledger, for each finite set of public names. -/
  hosting : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    WeakCorrespondence Restriction.source (Restriction.target publicNames)
  /-- **State structure**: a source state is hosted by the states whose atoms, under the issued names, read back as
  it. -/
  state : ∀ (publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name) {a : Pattern}
    {σ : Restriction.State}, (hosting publicNames).related a σ ↔ Restriction.Related publicNames a σ
  /-- **Every replication-free process whose free names are public is hosted**, by the store of its one atom. -/
  initial : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process},
    P.freeNames ⊆ publicNames → Restriction.replicationFree P = true →
      (hosting publicNames).related (Restriction.key P) (Restriction.initial P)
  /-- **Not strict**: heating is silent. -/
  notStrict : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    ¬ Strict (hosting publicNames)
  /-- **Parallel composition is the union** of stores whose occurrences and ledgers are apart. -/
  union : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    ParallelIsUnion
      (fun (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (σ : Restriction.State) =>
        Restriction.Related publicNames (Restriction.key P) σ)
      (· ||| ·) Restriction.storeUnion Restriction.Composable
  /-- **Structural congruence costs no firing**, scope extrusion and the exchange of restrictions included. -/
  equations : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    AbsorbsEquations
      (fun (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (σ : Restriction.State) =>
        Restriction.Related publicNames (Restriction.key P) σ)
      Mettapedia.Languages.ProcessCalculi.PiCalculus.Congruent
  /-- **Interchange preserved**: at a hosting state, two communications on disjoint occurrences complete two source
  steps by independent firings. -/
  interchange : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Restriction.Related publicNames a σ →
    ∀ {i₁ o₁ i₂ o₂ : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process}
      {x₁ y₁ z₁ x₂ y₂ z₂ : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
      {R₁ R₂ : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process} {k₁ k₂ : ℕ},
      i₁.1 = .input x₁ y₁ R₁ → o₁.1 = .output x₁ z₁ → i₂.1 = .input x₂ y₂ R₂ → o₂.1 = .output x₂ z₂ →
      i₁ ∈ σ.1.present → o₁ ∈ σ.1.present → i₂ ∈ σ.1.present → o₂ ∈ σ.1.present → i₁ ≠ i₂ → o₁ ≠ o₂ →
      (R₁.substitute y₁ z₁, k₁) ∉ σ.1.present → (R₂.substitute y₂ z₂, k₂) ∉ σ.1.present →
      (R₁.substitute y₁ z₁, k₁) ≠ (R₂.substitute y₂ z₂, k₂) →
        ∃ b b', Restriction.source.Step a b ∧ Restriction.source.Step a b' ∧
          PreservesInterchange (Restriction.store publicNames) (Restriction.Related publicNames)
            (Restriction.storeTransport publicNames) b b' σ
  /-- **Residue in the ledger** is exactly an issued name that nothing in the configuration mentions. -/
  ledgerResidue : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Restriction.Related publicNames a σ →
      (HoldsResidue (Restriction.Related publicNames) Restriction.LedgerPart a σ ↔
        ∃ n ∈ σ.2, n ∉ (Ledger.naming (Restriction.hidden publicNames)).state σ.1)
  /-- **Issued names are rigid**: at a state of guards where no input and output share a name, nothing fires. -/
  rigid : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {σ : Restriction.State},
    (∀ o ∈ σ.1.present, Restriction.heat o.1 = 0) →
    (∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name)
      (R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process), i.1 = .input x y R → o.1 ≠ .output x z) →
      ∀ σ', ¬ (Restriction.target publicNames).Step σ σ'

/-- **The entry of nested soups.** It covers one calculus, mobile ambients with restriction and without replication;
no other calculus of nested soups is hosted here. The source (`Nested.source`) is its processes read through their
canonical forms, and the hosted processes are the closed typed ones without replication whose free names are public.
A state is a root world, holding worlds within worlds, and the ledger of the names issued; an ambient is a world, its
name the one atom on the world's boundary, and it moves as a world, with everything inside it. Splitting, clearing,
issuing and enclosing are silent and lower the potential, the size of the atoms heating takes apart; opening, entering
and exiting are observed. The laws of the store hold for every rule set. The separating witnesses set what the store of
nested worlds does beside what a flat store does: the positive witnesses are firings of particular rule sets, and the
limits of a flat store hold for every flat rule set, or for every rule set that makes a bounded number of atoms per
firing. -/
structure NestedSoupsEntry : Type 1 where
  /-- The hosting on the store of nested worlds, for each finite set of public names. -/
  hosting : ∀ publicNames : Finset String, WeakCorrespondence Nested.source (Nested.Ambients.target publicNames)
  /-- **State structure**: a source state is hosted by the sound states that show it, under an enumeration of their
  issued names. -/
  state : ∀ (publicNames : Finset String) {a : Pattern} {σ : Nested.Ambients.State},
    (hosting publicNames).related a σ ↔ Nested.Ambients.Related publicNames a σ
  /-- **Every closed typed process without replication whose free names are public is hosted**, alone at the root
  with nothing issued. -/
  initial : type_of% @Nested.Ambients.initial_related
  /-- **Not strict**: heating is silent. -/
  notStrict : ∀ publicNames : Finset String, ¬ Strict (hosting publicNames)
  /-- **Structural congruence costs no firing**: equivalent processes are hosted by the same states. -/
  equations : type_of% @Nested.Ambients.absorbsEquations
  /-- **Parallel composition is the union of the root worlds**, for states whose ledgers are apart. -/
  union : type_of% @Nested.Ambients.parallelIsUnion
  /-- **Negative control: the ledgers must be apart.** The union of the states of `(νn)n[]` and `(νn)open n.0`, which
  both issued `n`, opens the world named `n`, while the composition of the two processes is stuck. -/
  sharedLedger : type_of% @Nested.Ambients.Controls.shared_ledger
  /-- **The membrane law**: what fires in a world fires in it at every position. -/
  membrane : type_of% @Nested.Fires.within.{0, 0}
  /-- **Locality**: a firing is a firing at one world, at one position; outside that world nothing changes. -/
  locality : type_of% @Nested.fires_iff_position.{0, 0}
  /-- **Firings in two worlds of a world commute**, in either order reaching the same world up to order. -/
  commuteInside : type_of% @Nested.commute_inside.{0, 0}
  /-- **A firing at a world commutes with one inside a world it does not take.** -/
  commuteHereInside : type_of% @Nested.commute_here_inside.{0, 0}
  /-- **With no worlds, a firing is a rewrite of a multiset of atoms** with the ledger. -/
  flat : type_of% @Nested.fires_flat_iff.{0, 0}
  /-- **Atoms in two worlds never fire together**: a rule takes and reads in one world. -/
  crossingNeverFires : type_of% @Nested.crossing_never_fires
  /-- **On a flat store, a rule that does not mention places fires across them.** -/
  flatCrossingFires : type_of% @Nested.flat_crossing_fires
  /-- **After two opens, the entry is the next firing** on nested worlds: an open moves the opened world's atoms and
  worlds into its parent. -/
  openOpenEnter : type_of% @Nested.Readiness.worlds_open_open_enter
  /-- **On the flat store of located atoms the entry waits**: from the atoms after the two opens, no two firings put the
  entering ambient inside its destination. -/
  locatedEntryWaits : type_of% @Nested.Readiness.located_entry_waits
  /-- **Copying a world is one firing**, whatever the world holds. -/
  divideFires : type_of% @Nested.divide_fires.{0, 0}
  /-- **Making `k` atoms takes at least `k / c` firings** of rules that make at most `c` atoms each. -/
  copiesNeedFirings : type_of% @Nested.copies_need_firings.{0, 0}
  /-- **Discarding a world is one firing**, whatever the world holds. -/
  discardFires : type_of% @Nested.discard_fires.{0, 0}
  /-- **Discarding takes a world whole**: nothing of the world is left behind. -/
  discardWhole : type_of% @Nested.discard_whole.{0, 0}
  /-- **No flat firing discards a place whole.** -/
  flatNeverDiscards : type_of% @Nested.flat_never_discards.{0, 0, 0}
  /-- **No flat run announces that a place is empty.** -/
  flatNeverAnnouncesEmpty : type_of% @Nested.flat_never_announces_empty.{0, 0, 0}
  /-- **Entry needs the boundary**: a working port and a shut one look alike without boundaries, yet the token enters
  through the first and nothing fires at the second. -/
  entryNeedsBoundary : type_of% @Nested.Boundaries.entry_needs_boundary
  /-- **No test of a world without its boundaries tells whether the token may enter.** -/
  noTestWithoutBoundaries : type_of% @Nested.Boundaries.no_test_without_boundaries
  /-- **With its boundary, a world realizes at most one cell.** -/
  realizesUnique : type_of% @Nested.Boundaries.realizes_unique

/-- **The entry of replication.** A replicated input `!x(y).R` is an atom that communications read without taking: a
replicated communication reads it, takes an output `x̄z` and makes `R{z/y}`. The store is the restriction entry's step
over atoms with the ledger of issued names, with this rule added. The source is the restriction entry's: π modulo the
static theory of its presentation, which identifies `!P | !P` with `!P` beyond structural congruence (`coarser`) and
changes no step. Placing replication by unfolding instead (take `!x(y).R`, make `x(y).R` and `!x(y).R`) serializes
every service through the replicated occurrence (`separating`) and runs for ever where the source is stuck
(`unfoldingNotHosted`). -/
structure ReplicationEntry : Type 1 where
  /-- The hosting on the store with its ledger and replicated communication, for each finite set of public names. -/
  hosting : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    WeakCorrespondence Restriction.source (Replication.target publicNames)
  /-- **State structure**: a source state is hosted by the sound states that show it. -/
  state : ∀ (publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name) {a : Pattern}
    {σ : Restriction.State}, (hosting publicNames).related a σ ↔ Replication.Related publicNames a σ
  /-- **Every process whose free names are public is hosted**, by the store of its one atom; replication included. -/
  initial : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process},
    P.freeNames ⊆ publicNames → (hosting publicNames).related (Restriction.key P) (Restriction.initial P)
  /-- **Not strict**: heating is silent. -/
  notStrict : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    ¬ Strict (hosting publicNames)
  /-- **Parallel composition is the union** of stores whose occurrences and ledgers are apart. -/
  union : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    ParallelIsUnion
      (fun (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (σ : Restriction.State) =>
        Replication.Related publicNames (Restriction.key P) σ)
      (· ||| ·) Restriction.storeUnion Restriction.Composable
  /-- **Structural congruence costs no firing.** -/
  equations : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    AbsorbsEquations
      (fun (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (σ : Restriction.State) =>
        Replication.Related publicNames (Restriction.key P) σ)
      Mettapedia.Languages.ProcessCalculi.PiCalculus.Congruent
  /-- **The presentation's static theory costs no firing**, the replication laws included. -/
  keys : ∀ publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name,
    AbsorbsEquations
      (fun (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (σ : Restriction.State) =>
        Replication.Related publicNames (Restriction.key P) σ)
      fun P Q => Restriction.key P = Restriction.key Q
  /-- **The source's theory is strictly coarser than structural congruence**: it identifies two copies of a replicated
  input with one. -/
  coarser : ∀ (x y : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name)
    (P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process),
    Restriction.key (Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P |||
        Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P) = Restriction.key (.replicate x y P) ∧
      ¬ Mettapedia.Languages.ProcessCalculi.PiCalculus.Congruent
        (Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P |||
          Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P) (.replicate x y P)
  /-- **Unfolding is no firing**: a state that holds `!x(y).P` holds `x(y).P | !x(y).P`. -/
  unfoldFree : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {x y : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {P : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process} {σ : Restriction.State},
    Replication.Related publicNames (Restriction.key (.replicate x y P)) σ →
      Replication.Related publicNames (Restriction.key
          (Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.input x y P |||
            Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P)) σ ∧
        ¬ CostsAtLeast (source := Restriction.source) (target := Replication.target publicNames)
          (Replication.Related publicNames) (Restriction.key
            (Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.input x y P |||
              Mettapedia.Languages.ProcessCalculi.PiCalculus.Process.replicate x y P)) σ 1
  /-- **A replicated communication is one firing** at a hosting state that holds the replicated input and an output
  on its channel. -/
  oneFiring : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Replication.Related publicNames a σ →
    ∀ {server output : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process}
      {x y z : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
      {R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process},
      server.1 = .replicate x y R → output.1 = .output x z → server ∈ σ.1.present → output ∈ σ.1.present →
        ∃ b σ', Restriction.source.Step a b ∧ (Replication.target publicNames).Step σ σ' ∧
          Replication.Related publicNames b σ'
  /-- **Footprint**: a replicated communication uses its output and its replicated input, and keeps the latter. -/
  footprint : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {σ : Restriction.State}
    (server output : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process)
    (x y z : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name)
    (R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process) (k : ℕ)
    (o : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process),
    o ∈ Hosting.footprint (Replication.store publicNames) (s := σ) (Replication.replication server output x y z R k) ↔
      o = output ∨ o = server
  /-- **Two clients of one replicated input interchange**: their replicated communications complete two source steps
  by independent firings. -/
  interchange : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Replication.Related publicNames a σ →
    ∀ {server o₁ o₂ : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process}
      {x y z₁ z₂ : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
      {R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process} {k₁ k₂ : ℕ},
      server.1 = .replicate x y R → o₁.1 = .output x z₁ → o₂.1 = .output x z₂ →
      server ∈ σ.1.present → o₁ ∈ σ.1.present → o₂ ∈ σ.1.present → o₁ ≠ o₂ →
      (R.substitute y z₁, k₁) ∉ σ.1.present → (R.substitute y z₂, k₂) ∉ σ.1.present →
      (R.substitute y z₁, k₁) ≠ (R.substitute y z₂, k₂) →
        ∃ b b', Restriction.source.Step a b ∧ Restriction.source.Step a b' ∧
          PreservesInterchange (Replication.store publicNames) (Replication.Related publicNames)
            (Replication.storeTransport publicNames) b b' σ
  /-- **Separating witness, independence**: at the store of `!a(y).0 | āa | āa` the reading store preserves an
  interchange, and the unfolding store preserves none, in any transport. -/
  separating : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {a y : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}, a ∈ publicNames →
    ∀ T : Transport.{0, 0, 0, 0, 0, 0, 0} (Replication.Unfolding.unfoldStore publicNames),
      (∃ b b', Restriction.source.Step (Restriction.key (Restriction.readback []
          [(Replication.Controls.server a y, 0), (Replication.Controls.client a, 1),
            (Replication.Controls.client a, 2)])) b ∧
        Restriction.source.Step (Restriction.key (Restriction.readback []
          [(Replication.Controls.server a y, 0), (Replication.Controls.client a, 1),
            (Replication.Controls.client a, 2)])) b' ∧
        PreservesInterchange (Replication.store publicNames) (Replication.Related publicNames)
          (Replication.storeTransport publicNames) b b' (Replication.Controls.twoClients a y)) ∧
      ∀ b b', ¬ PreservesInterchange (Replication.Unfolding.unfoldStore publicNames) (Replication.Related publicNames)
        T b b' (Replication.Controls.twoClients a y)
  /-- **Separating witness, divergence**: no weak correspondence into the unfolding store relates `!a(y).0`, which has
  no source step, to a sound state that holds a copy of it. -/
  unfoldingNotHosted : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
    {a y : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}, a ∈ publicNames →
    ∀ (W : WeakCorrespondence Restriction.source (Replication.Unfolding.unfoldTarget publicNames))
      {σ : Restriction.State}, Replication.Unfolding.HoldsServer publicNames a y σ →
        ¬ W.related (Restriction.key (Replication.Controls.server a y)) σ
  /-- **Residue in the ledger** is exactly an issued name that nothing in the configuration mentions. -/
  ledgerResidue : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Replication.Related publicNames a σ →
      (HoldsResidue (Replication.Related publicNames) Restriction.LedgerPart a σ ↔
        ∃ n ∈ σ.2, n ∉ (Ledger.naming (Restriction.hidden publicNames)).state σ.1)
  /-- **A second copy of a replicated input is residue.** -/
  serverResidue : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {a : Pattern}
    {σ : Restriction.State}, Replication.Related publicNames a σ →
    ∀ {o₁ o₂ : Ledger.Occ Mettapedia.Languages.ProcessCalculi.PiCalculus.Process},
      o₁ ∈ σ.1.present → o₂ ∈ σ.1.present → o₁ ≠ o₂ →
      ∀ {x y : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name}
        {R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process},
        o₁.1 = .replicate x y R → o₂.1 = .replicate x y R →
          HoldsResidue (Replication.Related publicNames) Restriction.OccurrencePart a σ
  /-- **Issued names are rigid**: at a state of guards where no input or replicated input shares a channel with an
  output, nothing fires. -/
  rigid : ∀ {publicNames : Finset Mettapedia.Languages.ProcessCalculi.PiCalculus.Name} {σ : Restriction.State},
    (∀ o ∈ σ.1.present, Restriction.heat o.1 = 0) →
    (∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Mettapedia.Languages.ProcessCalculi.PiCalculus.Name)
      (R : Mettapedia.Languages.ProcessCalculi.PiCalculus.Process),
      (i.1 = .input x y R ∨ i.1 = .replicate x y R) → o.1 ≠ .output x z) →
      ∀ σ', ¬ (Replication.target publicNames).Step σ σ'

/-- **The entry of read-only rules.** Positive range-restricted rules (`SetStoreSyntax.Propagates`), read as their
ground instances, run on the set store with one member per firing. A set of facts is hosted by the ground state that
holds exactly those facts. The target is the set-store step, not the step of a program at one frame, so the entry has no
axis point. The number of members per firing is an axis of its own, and the completed outcome does not depend on it.
The rules take nothing, so the entry is at both points of the stuttering axis of the set-store step. -/
structure ReadOnlyEntry : Type 1 where
  /-- The hosting on the set-store step, one member per firing. -/
  hosting : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming),
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) → WeakCorrespondence (ReadOnly.source P) (ReadOnly.target timing P)
  /-- **Strict**: one firing for one source step. -/
  strict : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming)
    (pure : ∀ rule ∈ P, SetStoreSyntax.Propagates rule), Strict (hosting timing pure)
  /-- **State structure**: a set of facts is hosted by the ground state that holds exactly those facts. -/
  state : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming)
    (pure : ∀ rule ∈ P, SetStoreSyntax.Propagates rule) {facts state : Finset (Mettapedia.Logic.LP.Term signature)},
      (hosting timing pure).related facts state ↔ facts = state ∧ SetStoreSyntax.GroundRows state
  /-- **The target step is the source step** at every ground state: a one-member firing is one ground instance. -/
  stepIff : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming),
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) → ∀ {rows after : Finset (Mettapedia.Logic.LP.Term signature)},
      SetStoreSyntax.GroundRows rows →
        (SetStoreSyntax.DisciplinedStep .one timing P rows after ↔
          SetStoreClosure.Step (SetStoreSyntax.consequence (P := P)) rows after)
  /-- **Footprint**: an admitted firing takes no occurrence. -/
  noTakes : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))},
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) → ∀ (rows : Finset (Mettapedia.Logic.LP.Term signature))
      (bag : SetStore.Candidate P), bag.Admits SetStoreSyntax.X (SetStore.represent rows) → bag.selection.taken = []
  /-- **Interchange**: two firings from one ground state are joined by at most one firing each. -/
  interchange : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming),
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) → ∀ {rows first second : Finset (Mettapedia.Logic.LP.Term signature)},
      SetStoreSyntax.GroundRows rows → SetStoreSyntax.DisciplinedStep .one timing P rows first →
        SetStoreSyntax.DisciplinedStep .one timing P rows second →
          ∃ joined, Relation.ReflGen (SetStoreSyntax.DisciplinedStep .one timing P) first joined ∧
            Relation.ReflGen (SetStoreSyntax.DisciplinedStep .one timing P) second joined
  /-- **Quiescence is the least model**: a state reached from a ground seed is terminal exactly when its facts are the
  least closure of the seed. -/
  quiescent : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (timing : SetStore.AskTiming),
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) → ∀ {seed after : Finset (Mettapedia.Logic.LP.Term signature)},
      SetStoreSyntax.GroundRows seed → Relation.ReflTransGen (SetStoreSyntax.DisciplinedStep .one timing P) seed after →
        (SetStoreSyntax.TerminalWith .one timing P after ↔
          (after : Set (Mettapedia.Logic.LP.Term signature)) =
            SetStoreClosure.closure (SetStoreSyntax.consequence (P := P)) seed)
  /-- **The completed outcome does not depend on the firing discipline**: one member, rounds, synchronous, joint,
  every match, maximal or unique firings reach the same terminal state from a ground seed. -/
  outcomesAgree : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (_slots : signature.vars ≃ ℕ)
    (first second : SetStoreSyntax.Discipline) (firstTiming secondTiming : SetStore.AskTiming),
    (∀ rule ∈ P, SetStoreSyntax.Propagates rule) →
      ∀ (sites : List P.Site), (∀ i, i ∈ sites) →
        ∀ {seed left right : Finset (Mettapedia.Logic.LP.Term signature)}, SetStoreSyntax.GroundRows seed →
          Relation.ReflTransGen (SetStoreSyntax.DisciplinedStep first firstTiming P) seed left →
          Relation.ReflTransGen (SetStoreSyntax.DisciplinedStep second secondTiming P) seed right →
          SetStoreSyntax.TerminalWith first firstTiming P left →
          SetStoreSyntax.TerminalWith second secondTiming P right →
          (first = .unique → SetStoreSyntax.Determinate (P := P) left) →
          (second = .unique → SetStoreSyntax.Determinate (P := P) right) → left = right
  /-- **Parallel composition is union** of hosting states. -/
  union : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols],
    ParallelIsUnion (ReadOnly.Related (signature := signature)) (· ∪ ·) (· ∪ ·) (fun _ _ => True)
  /-- **Both points of the stuttering axis**: the rules take nothing, so the set-store step is the same whether or not
  a firing that takes a fact and whose result is the state is a step. -/
  stuttering : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))} (discipline : SetStoreSyntax.Discipline)
    (timing : SetStore.AskTiming), (∀ rule ∈ P, SetStoreSyntax.Propagates rule) →
      ∀ {rows after : Finset (Mettapedia.Logic.LP.Term signature)},
        (SetStoreSyntax.DisciplinedStepWith .taking discipline timing P rows after ↔
          SetStoreSyntax.DisciplinedStep discipline timing P rows after)
  /-- **No residue** at any hosting state. -/
  noResidue : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}}
    {facts state : Finset (Mettapedia.Logic.LP.Term signature)}, ReadOnly.Related facts state →
      ¬ HoldsResidue ReadOnly.Related (fun part whole : Finset (Mettapedia.Logic.LP.Term signature) => part ⊂ whole)
        facts state
  /-- **Limit: no read-only program reads absence.** No least closure contains a fact exactly when another fact is
  absent from the seed. -/
  cannotReadAbsence : ∀ {signature : Mettapedia.Logic.LP.LPSignature.{0, 0, 0, 0}} [DecidableEq signature.vars]
    [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
    {P : Program.{0, 0, 0} (OneFrame.Terms (Mettapedia.Logic.LP.Term signature))}
    (absent present : Mettapedia.Logic.LP.Term signature),
    ¬ ∀ seed : Finset (Mettapedia.Logic.LP.Term signature),
      present ∈ SetStoreClosure.closure (SetStoreSyntax.consequence (P := P)) seed ↔ absent ∉ seed

/-- **The demand route**: every presentation the uniform compiler accepts is hosted in the may sense by the run of its
clauses. The run holds the whole term in one row, and no weak correspondence relates a term without infinite runs to a
state at its row. The clause rules only read rows and make rows: on the bag store they never quiesce, and on the set
store, which holds each row once, they reach the same rows and saturate at the least model. -/
structure DemandEntry where
  /-- **The may-hosting** of the sorted GSLT of every accepted presentation. -/
  hosting : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type},
    ModuleProgram.compileAt library m type supply policy = .ok out → ∀ (env : RelationEnv),
      out.entry.SortedRows env → DataRows env out.entry.language → ∀ {bound : List TypeExpr},
        bound ∈ collectionFreeContexts FreeTypeContext.empty → ∀ (O : Type) [DecidableEq O] [Infinite O],
          MayHosting
            (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
              (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
            (programSystem O (runProgram (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
              EquationRules.moves))
  /-- **State structure**: a state represents the term at whose row it is. -/
  represents : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type}
    (emitted : ModuleProgram.compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty) (O : Type) [DecidableEq O] [Infinite O]
    {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type} {state : SState O},
      (hosting emitted env envRows data legal O).represents s state ↔
        AtRowState (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
          (EquationRules.placeRow bound type s.1) state
  /-- **Not weak**: no weak correspondence relates a term without infinite runs to a state at its row. -/
  notWeak : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type},
    ModuleProgram.compileAt library m type supply policy = .ok out → ∀ (env : RelationEnv) {bound : List TypeExpr}
      (O : Type) [DecidableEq O] [Infinite O]
      (C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (programSystem O (runProgram (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
          EquationRules.moves)))
      {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type},
      Acc (fun after before => ObjectMove env out.entry.language.eraseBinderMetadata bound type before after) s →
        ∀ {state : SState O}, AtRowState (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
          (EquationRules.placeRow bound type s.1) state → ¬ C.related s state
  /-- **Witness of `notWeak`**: in the run of the empty program along one relation, a row is a source state without
  infinite runs, represented at the state of its image, from which the run fires for ever; no weak correspondence
  relates the two. -/
  normalForm : ∀ (R : Relations) (x : Expr),
    (DemandRoute.demandMay (O := ℕ) (R := R) (moves := [0]) DemandRoute.Controls.empty_moded).represents x
        (rowState (current x)) ∧
      Acc (fun after before => Moves R [] [0] before after) x ∧
      ¬ Acc (fun next state => (programSystem ℕ (runProgram R [] [0])).Step state next) (rowState (current x)) ∧
      ∀ C : WeakCorrespondence (equalityGSLT Expr (Moves R [] [0])) (programSystem ℕ (runProgram R [] [0])),
        ¬ C.related x (rowState (current x))
  /-- **The bag store never quiesces**: from a demand that starts a clause, every state that the clause rules reach
  has a firing to a different state. -/
  bagNeverQuiesces : ∀ (R : Relations) (program : List Clause) {index : ℕ} {c : Clause}, program[index]? = some c →
    ∀ {θ : ℕ → Expr} {bag : Multiset Expr}, DemandTransformation.demand c.relation (inst θ c.input) ∈ bag →
      ∀ {later : Multiset Expr}, (bagSystem R (DemandTransformation.demandRules program)).MultiStep bag later →
        ∃ next, (bagSystem R (DemandTransformation.demandRules program)).Step later next ∧ next ≠ later
  /-- **The two stores reach the same rows**: the least closure of a bag's rows under the clause rules on the set
  store is what bag runs of the clause rules reach. -/
  sameRows : ∀ (R : Relations) (program : List Clause) {bag : Multiset Expr} {row : Expr},
    row ∈ SetStoreClosure.closure (DemandSaturation.consequence R (DemandTransformation.demandRules program))
        bag.toFinset ↔
      ∃ later : Multiset Expr, (bagSystem R (DemandTransformation.demandRules program)).MultiStep bag later ∧
        row ∈ later
  /-- **Saturation on the set store**: a terminal set-store state reached from sound rows holding a demand holds
  exactly the answers that the least model of the clauses derives at that demand. -/
  saturates : ∀ (R : Relations) (program : List Clause) {bag : Multiset Expr},
    (∀ row ∈ bag, DemandTransformation.RowSound R program row) → ∀ {relation : ℕ} {x : Expr},
      DemandTransformation.demand relation x ∈ bag → ∀ {rows : Finset Expr},
        Relation.ReflTransGen
          (SetStoreClosure.Step (DemandSaturation.consequence R (DemandTransformation.demandRules program)))
          bag.toFinset rows →
        SetStoreClosure.Terminal (DemandSaturation.consequence R (DemandTransformation.demandRules program)) rows →
          ∀ y, DemandTransformation.answer relation x y ∈ rows ↔ DemandTransformation.Derives R program relation x y
  /-- **Saturation finishes exactly when the least closure is finite**: from any seed, a set-store run of the clause
  rules reaches a terminal state iff the least closure of the seed is finite. -/
  finishesIffFinite : ∀ (R : Relations) (program : List Clause) (seed : Finset Expr),
    (∃ rows, Relation.ReflTransGen
        (SetStoreClosure.Step (DemandSaturation.consequence R (DemandTransformation.demandRules program))) seed rows ∧
      SetStoreClosure.Terminal (DemandSaturation.consequence R (DemandTransformation.demandRules program)) rows) ↔
    (SetStoreClosure.closure (DemandSaturation.consequence R (DemandTransformation.demandRules program)) seed).Finite
  /-- **Witness that saturation finishes**: for the one-clause program `p(x, x)`, the set-store run from a demand
  reaches a terminal state. -/
  finishes : ∃ rows, Relation.ReflTransGen (SetStoreClosure.Step (DemandSaturation.consequence
      DemandSaturation.Controls.noRelations (DemandTransformation.demandRules [DemandSaturation.Controls.same])))
      ({DemandTransformation.demand 0 DemandSaturation.Controls.a} : Multiset Expr).toFinset rows ∧
    SetStoreClosure.Terminal (DemandSaturation.consequence DemandSaturation.Controls.noRelations
      (DemandTransformation.demandRules [DemandSaturation.Controls.same])) rows
  /-- **Not uniform**: the union of two stores at rows is at no row, so parallel composition is store union under no
  composability by which two such stores meet. -/
  notUniform : ∀ (R : Relations) (program : List Clause) (par : Expr → Expr → Expr)
    (composable : Multiset Expr → Multiset Expr → Prop),
    (∃ x y first second, AtRow R program x first ∧ AtRow R program y second ∧ composable first second) →
      ¬ ParallelIsUnion (AtRow R program) par (· + ·) composable
  /-- **Residue**: a store at a row other than its image holds residue. -/
  residue : ∀ (R : Relations) (program : List Clause) {x : Expr} {bag : Multiset Expr}, AtRow R program x bag →
    bag ≠ {current x} → HoldsResidue (AtRow R program) (· < ·) x bag
  /-- **Cost**: a move of the compiler's run costs at least eight firings. -/
  cost : ∀ {language : LanguageDef.Source} {supply : List String} {program : List Clause},
    EquationRules.clausesOf language supply = .ok program → ∀ (R : Relations) {x y : Expr}, y ≠ x →
      CostsAtLeast (source := equalityGSLT Expr (Moves R program EquationRules.moves))
        (target := bagSystem R (runRules program EquationRules.moves)) (AtRow R program) y
        ({current x} : Multiset Expr) 8
  /-- **No interchange**: no two moves interchange, in any transport of the step of the run at one frame. -/
  noInterchange : ∀ (R : Relations) (program : List Clause) (moves : List ℕ) {O : Type} [DecidableEq O],
    (∀ c ∈ program, Moded c) →
      ∀ (T : Transport.{0, 0, 0, 0, 0, 0, 0} (step X O E (runProgram R program moves)).toStep) {s : SState O}
      {x : Expr}, AtRowState R program x s → ∀ {y₁ y₂ : Expr}, y₁ ≠ x → y₂ ≠ x →
        ¬ PreservesInterchange (step X O E (runProgram R program moves)).toStep (AtRowState R program) T y₁ y₂ s
  /-- **Axis point** of the target step. -/
  axis : ∀ (R : Relations) (program : List Clause) (moves : List ℕ), AxisPoint (runProgram R program moves)

/-- **The entry of reduction in evaluation contexts.** A presentation with an evaluation declaration (`Spec`: its value
constructors, and the strict argument positions of each constructor, in order) whose rewrites are premise-free and
first-order, with applications as left sides (`EvaluationContexts.Admitted`, decided by `admits`), is hosted by its own
rules, one in-place clause per live rewrite, on the addressed step (`RuleDomains.Fires`) at the parts that the
declaration's licence permits (`EvaluationContexts.licence`, a `Policy`). A redex is ready when its arguments at strict
positions are values. No policy expresses readiness (`readiness`) and no finite set of constructor patterns presents
the values (`valuesNotFinite`), so an unknown at a strict position ranges over values (`EvaluationContexts.frame`). The
target is a firing followed by settling, which reads the firing's knowledge at its solutions (`SettledStep`); no weak
correspondence reaches the firing relation alone (`rawStops`). The target is not the step of a program at one frame,
so the entry has no axis point. -/
structure EvaluationContextsEntry : Type 1 where
  /-- **The class is decided.** -/
  decided : type_of% @EvaluationContexts.admitted_iff
  /-- **The licence is exact**: a contextual step at a path the licence permits is a step in a declared evaluation
  context, and conversely, for every declaration and every root relation. -/
  licence : type_of% @EvaluationContexts.context_iff_lowered
  /-- **The clauses are the rules**: the contraction of the clauses, one per live rewrite, is the root contraction of
  the rules. -/
  contraction : type_of% @EvaluationContexts.contracts_iff
  /-- **One firing per source step**, its successor read at every solution of its knowledge. -/
  firing : type_of% @EvaluationContexts.fired_iff_step
  /-- The hosting on a firing followed by settling. -/
  hosting : ∀ {O : Type} [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source}
    (spec : Control.AuthoredEvaluation.Spec), EvaluationContexts.Admitted lang → O →
      WeakCorrespondence (equalityGSLT Pattern (Control.AuthoredEvaluation.SourceStep env lang spec))
        (equalityGSLT (RuleSyntax.State (@RuleSyntax.Metagraph.RuleDomains.Values Unit) O)
          (EvaluationContexts.SettledStep spec.declaration lang))
  /-- **Strict**: one firing and its settling for one source step. -/
  strict : ∀ {O : Type} [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source}
    (spec : Control.AuthoredEvaluation.Spec) (ok : EvaluationContexts.Admitted lang) (o₀ : O),
      Strict (hosting env spec ok o₀)
  /-- **State structure**: a term is hosted by the state with no knowledge whose one occurrence it labels. -/
  state : ∀ {O : Type} [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source}
    (spec : Control.AuthoredEvaluation.Spec) (ok : EvaluationContexts.Admitted lang) (o₀ : O) {a : Pattern}
    {s : RuleSyntax.State (@RuleSyntax.Metagraph.RuleDomains.Values Unit) O},
      (hosting env spec ok o₀).related a s ↔
        s.knowledge = [] ∧ s.present = {o₀} ∧ s.label o₀ = EvaluationMetagraphValues.tree a
  /-- **The write is at the redex's address**: a settled step edits one occurrence at the path of a ready redex, by
  its contractum, and changes no other occurrence. -/
  write : type_of% @EvaluationContexts.settled_write
  /-- **No residue.** -/
  noResidue : ∀ {O : Type} [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source}
    (spec : Control.AuthoredEvaluation.Spec) (ok : EvaluationContexts.Admitted lang) (o₀ : O) {a : Pattern}
    {s : RuleSyntax.State (@RuleSyntax.Metagraph.RuleDomains.Values Unit) O},
      (hosting env spec ok o₀).related a s →
        ¬ HoldsResidue (hosting env spec ok o₀).related
          (fun x y : RuleSyntax.State (@RuleSyntax.Metagraph.RuleDomains.Values Unit) O =>
            x.present ⊂ y.present) a s
  /-- **At the policy `top`, the flat root hosting**: with no strict position and no value, a settled step answers
  each step of the flat root program, and conversely, between states that host the same term. -/
  flatRoot : type_of% @EvaluationContexts.top_flatRoot
  /-- **Negative control: the firing relation alone does not host.** After one firing the occurrence holds an unknown
  and the knowledge an equation; no clause descends into the unknown, while the source steps on. -/
  rawStops : type_of% @EvaluationContexts.Controls.no_raw_hosting
  /-- **Negative control: no policy expresses readiness.** The clause whose unknowns range over every tree fires at the
  root of `K(A, Loop)` under every policy, reading as `A`, and call by value has no such step. -/
  readiness : type_of% @EvaluationContexts.Controls.policy_does_not_express_readiness
  /-- **Values are not finitely presented** by constructor patterns. -/
  valuesNotFinite : type_of% @EvaluationContexts.values_not_finitely_presented

/-- **The route rule by rule**: every presentation the uniform compiler accepts is hosted in the may sense by the run
that hosts each rule's clause at the current term (`Premises.Compiler`). The compiler's move by a step is unfolded
through each rule's clause, the move by an equation step is hosted unless the language is equation-free, and nothing is
seeded. A rule whose clause asks nothing moves in one firing; a rule whose clause asks starts an instance at the current
term, passes its goals by the clause rules, asks by demand and finishes at the current term. The demand route is the
case with no hosted clause, and the run where every hosted clause asks nothing and nothing is seeded is a strict weak
correspondence. That is the case of an equation-free presentation whose compiled clauses of the step relation ask
nothing (`Premises.FirstOrder.asksNothing`), so the run hosts it strictly at its sorted terms. Rules that are
first-order with relation queries and freshness conditions as premises ask nothing, and so do rules that use a name
under the binders it was matched under; the flat root compiler accepts only first-order rules. On the bag store the start
of a rule that asks fires again at every firing; the class of premises has its entry on the set store
(`PremisesEntry`). -/
structure PerRuleEntry : Type 1 where
  /-- **The may-hosting** of the sorted GSLT of every accepted presentation, by its run rule by rule. -/
  hosting : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type},
    ModuleProgram.compileAt library m type supply policy = .ok out → ∀ (env : RelationEnv),
      out.entry.SortedRows env → DataRows env out.entry.language → ∀ {bound : List TypeExpr},
        bound ∈ collectionFreeContexts FreeTypeContext.empty → ∀ (O : Type) [DecidableEq O] [Infinite O],
          MayHosting
            (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
              (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
            (programSystem O (specialized rows
              (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
              {ρ | ρ ∈ Premises.Compiler.perRuleRules out.entry.language.eraseBinderMetadata out.clauses}))
  /-- **State structure**: a state represents the term at whose row it is, in the program run rule by rule. -/
  represents : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type}
    (emitted : ModuleProgram.compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty) (O : Type) [DecidableEq O] [Infinite O]
    {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type} {state : SState O},
      (hosting emitted env envRows data legal O).represents s state ↔
        AtRowState (premiseRelations env out.entry.language.eraseBinderMetadata)
          (Premises.Compiler.perRuleProgram out.entry.language.eraseBinderMetadata out.clauses)
          (EquationRules.placeRow bound type s.1) state
  /-- **The demand route is the case with no hosted clause.** -/
  universal : ∀ (program : List Clause) (seeded : List ℕ),
    Premises.PerRule.composedRules program seeded [] = runRules program seeded
  /-- **One firing per rule that asks nothing**: a clause of the step relation that asks no question moves the image
  of a term at a place to the image of its successor in one firing. -/
  direct : ∀ {R : Relations} {language : LanguageDef.Source} {program : List Clause} {c : Clause}, c ∈ program →
    c.relation = DemandRules.stepRelation → ∀ {conditions : List (Condition ℕ Tm)},
      Premises.PerRule.conditionsOf c.body = some conditions → ∀ {θ : ℕ → Expr},
        (∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) → ∀ context sort : Expr,
          (bagSystem R (Premises.Compiler.perRuleRules language program)).Step
            ({current (.app context (.app sort (inst θ c.input)))} : Multiset Expr)
            ({current (.app context (.app sort (inst θ c.output)))} : Multiset Expr)
  /-- **Quiet where no rule applies**: in an equation-free language, the image of a term at a place that no clause of
  the step relation matches has no firing. -/
  quiet : ∀ {R : Relations} {language : LanguageDef.Source} {program : List Clause}, language.isEquationFree = true →
    ∀ {context sort x : Expr},
      (∀ c ∈ program, c.relation = DemandRules.stepRelation → ∀ θ : ℕ → Expr, inst θ c.input ≠ x) →
        ∀ next : Multiset Expr, ¬ (bagSystem R (Premises.Compiler.perRuleRules language program)).Step
          ({current (.app context (.app sort x))} : Multiset Expr) next
  /-- **The flat end is strict**: when every hosted clause asks nothing and nothing is seeded, the run is a strict weak
  correspondence at images. -/
  flat : ∀ {R : Relations} {program : List Clause} {moves top : List ℕ}
    (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → Premises.PerRule.conditionsOf c.body ≠ none)
    (covers : Premises.PerRule.Covers R program moves [] top),
      Strict (Premises.PerRule.directWeak R program direct covers)
  /-- **Strict on the sorted source where nothing is asked**: every accepted, equation-free presentation whose compiled
  clauses of the step relation ask nothing is hosted strictly by its run rule by rule at one frame, in every context
  with no variable of a collection type; a state is related to a term exactly when it reads as one atom, the term at
  its place marked current. -/
  sorted : ∀ {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type},
    ModuleProgram.compileAt library m type supply policy = .ok out → ∀ (env : RelationEnv),
      out.entry.SortedRows env → DataRows env out.entry.language → ∀ {bound : List TypeExpr},
        bound ∈ collectionFreeContexts FreeTypeContext.empty →
          out.entry.language.eraseBinderMetadata.isEquationFree = true →
            Premises.FirstOrder.asksNothing out.clauses = true → ∀ (O : Type) [DecidableEq O] [Infinite O],
              ∃ C : WeakCorrespondence
                  (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
                    (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
                  (programSystem O (specialized rows
                    (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
                    {ρ | ρ ∈ Premises.Compiler.perRuleRules out.entry.language.eraseBinderMetadata out.clauses})),
                Strict C ∧ ∀ s state, C.related s state ↔
                  ReadsBag state ({current (EquationRules.placeRow bound type s.1)} : Multiset Expr)
  /-- **First-order rules ask nothing**: the compiled clauses of a language whose rules are first-order, with relation
  queries and freshness conditions as premises, ask nothing. -/
  firstOrder : ∀ {language : LanguageDef.Source} {supply : List String} {program : List Clause},
    EquationRules.clausesOf language supply = .ok program →
      (∀ rule ∈ language.rewrites, Premises.FirstOrder.firstOrderRule rule = true) →
        Premises.FirstOrder.asksNothing program = true
  /-- **Positive control beyond first-order**: a rule with a binder whose name is used under the binder it was matched
  under is not first-order, and its clause asks nothing. -/
  beyondFirstOrder : type_of% @Premises.FirstOrder.Controls.sameDepth_asksNothing
  /-- **The flat root class lies inside**: every rule of a language that the flat root compiler accepts is
  first-order. -/
  rootFirstOrder : ∀ {language : LanguageDef.Source} {schemas : List (Tm × Tm)},
    RootRewritesOnTheStep.compile language = .ok schemas →
      ∀ rule ∈ language.rewrites, Premises.FirstOrder.firstOrderRule rule = true
  /-- **Negative control: the move by a step, hosted without unfolding, starts at the image of every place.** -/
  startsEverywhere : ∀ {R : Relations} {program : List Clause} {seeded top : List ℕ} {index : ℕ}, index ∈ top →
    program[index]? = some EquationRules.stepMoveClause → ∀ context sort x : Expr,
      ∃ next, (bagSystem R (Premises.PerRule.composedRules program seeded top)).Step
        ({current (.app context (.app sort x))} : Multiset Expr) next

/-- **The entry of rewriting with step premises.** The route rule by rule runs on the set-store step, whose states hold
each atom once (`ComputedConditions.setStoreSystem`): a firing that takes nothing is a step only when it adds an atom, so
the start of a clause that asks fires once per instance, and a firing that takes is one move, even when its result is
the state. Every presentation the uniform compiler accepts is hosted wherever the least closures, under the rules that
take nothing, of the images of its sorted terms are finite; a state is related to a term exactly when it holds the
encodings of a set whose one current atom is the term at its place, each of whose atoms states what it says and lies in
the closure of the image of a sorted term. The finite closures are necessary: from a set whose closure is infinite the
set store runs for ever, so no weak correspondence into it relates a term without infinite runs to that set; for terms
with no infinite run, hosting at the images holds exactly when the closures there are finite. The closure at an image is
read at the source: it is the term's tables, and it is finite exactly when there are finitely many calls from the term
and each clause has finitely many rooted instances after each goal and finitely many answers; no one of the three
follows from the other two. On the bag store no weak correspondence relates such a term to a state at its row
(`DemandEntry.notWeak`). The instances stay in the store after their answers, so a set other than an image holds
residue. The tables are finite at every term when the calls descend in a well-founded order over a module of relations
settled by a proof of their own. Decidable checks establish descent, each a case of the next: by ranks of relations,
parts of inputs and linear size facts; by levels of clauses, which rank a question by the clauses that may answer it;
and by lists of stages compared one after another. The library of unification, relations 7 to 16 of every compiled
program, has finite calls, so a check that passes with the library settled saturates the run rule by rule. Descent is
sufficient, not necessary: a call that reaches itself admits no descent, whether its tables are finite or not, and calls
fed by growing answers, or one call answered by every numeral, have infinite tables. Two more checks go further: calls
compared by weighted measures, and calls bounded in size, which accept a call that reaches itself (division by zero)
when the sizes bound it. The target is the set-store step,
like the read-only entry's, so the entry has no axis point. -/
structure PremisesEntry : Type 1 where
  /-- **The hosting on the set-store step** of every accepted presentation whose rules saturate at the images of its
  sorted terms, by its run rule by rule, at the point of the stuttering axis where a firing that takes an atom and whose
  result is the state is a step, with the state structure: a state is related to a term exactly when it holds the
  encodings of a set at the term at its place that lies within the closures at the images of sorted terms. -/
  hosting : type_of% @Premises.Saturation.compileAt_perRule_setStore
  /-- **The hosting on the set store of the rows**, which the set-store step lifts: a set is related to a term exactly
  when it is at the term at its place and lies within the closures at the images of sorted terms. -/
  rows : type_of% @Premises.Saturation.compileAt_perRule_set
  /-- **The lift**: from the encodings of a set, a step of the set-store step at that point is one firing on the set. -/
  stepIff : type_of% @ComputedConditions.disciplinedStepWith_taking_iff
  /-- **The hosting of a composed run of clauses** at the terms of a set closed under moves where the rules saturate at
  the images: the hosted clauses cover the moves, and the clauses of the seeded relations run by demand. -/
  composed : type_of% @Premises.Saturation.setWeak
  /-- **On rules that take nothing the set store is the closure step** of their ground instances. -/
  readOnly : type_of% @Premises.Saturation.setStep_iff_closureStep
  /-- **Runs stop** from a set at a term with no infinite run. -/
  stops : type_of% @Premises.Saturation.runs_stop
  /-- **A set with no firing is at a normal form**, with no hypothesis on closures. -/
  normal : type_of% @Premises.Saturation.terminal_normal
  /-- **A set with no firing holds exactly the least model's answers to its demands.** -/
  answers : type_of% @Premises.Saturation.terminal_answers
  /-- **The finite closures are necessary**: a weak correspondence into the set store relates a term without infinite
  runs only to sets whose closure is finite. -/
  necessary : type_of% @Premises.Saturation.finite_of_weak.{0}
  /-- **The finite closures are necessary on the set-store step too**: a weak correspondence into it relates a term
  without infinite runs only to the encodings of sets whose closure is finite. -/
  necessaryAtStep : type_of% @Premises.Saturation.finite_of_setStoreWeak.{0}
  /-- **Saturation at the images is exact**: for terms with no infinite run, a weak correspondence into the set store
  relates every term to its image exactly when the rules saturate at the images. -/
  exact : type_of% @Premises.Saturation.hosted_iff_saturates
  /-- **The closure at the image of a term is its tables**: the current atom, the demands of the calls from the term,
  the instances of the clauses rooted at it after each goal, and their answers. -/
  tables : type_of% @Premises.Tabling.closure_eq_tables
  /-- **Saturation read at the source**: the rules saturate at the images of some terms exactly when each has finitely
  many calls, and each clause has finitely many rooted instances after each goal and finitely many answers. -/
  tabling : type_of% @Premises.Tabling.saturates_iff
  /-- Completed private returns have the same answers as clause derivations. -/
  privateReturns : type_of% @Premises.ClauseCalls.returns_iff_derives
  /-- The demand program and the private calls give the same answers. -/
  privateDemand : type_of% @Premises.ClauseCalls.returns_iff_demand_answer
  /-- At a called request, the answer table agrees with private returns. -/
  privateTables : type_of% @Premises.ClauseCalls.returns_iff_table_answer
  /-- Matching a clause's inputs and then its premise replies in order gives exactly the grounded call answers. -/
  productiveReturns : type_of% @Premises.ProductiveCalls.returns_iff_grounded_calls
  /-- Productive calls and demand saturation give the same answers for moded clauses. -/
  productiveDemand : type_of% @Premises.ProductiveCalls.returns_iff_demand_answer
  /-- Passing ordered premise derivations to an open derivation computes its composite. -/
  certificateReturn : type_of% @Premises.CertificateCalls.replay_arrow
  /-- **Where every clause binds its output, the answers follow**: finite tables are finitely many calls and
  instances. -/
  outputsBound : type_of% @Premises.Tabling.finiteTables_iff_of_outputs
  /-- **Hosting at the images is finite tables**, for terms with no infinite run. -/
  hostedIffTables : type_of% @Premises.Tabling.hosted_iff_finiteTables
  /-- **From a set whose closure is infinite the set store runs for ever.** -/
  diverges : type_of% @Premises.Saturation.diverges
  /-- **Residue**: a set at a term other than its image holds residue. -/
  residue : type_of% @Premises.Saturation.atSet_holdsResidue
  /-- **Positive control**: for `a ⇝ b` and `c ⇝ y if a ⇝ y`, a run of the set store from the image of `c` stops at
  `b`, and every run from there stops. -/
  quiesces : type_of% @Premises.Saturation.Controls.c_reaches_b
  /-- **Negative control: the bag store never stops** from the image of `c`; the start of `c` fires for ever. -/
  bagForever : type_of% @Premises.Saturation.Controls.bag_runs_forever
  /-- **Negative control: an infinite closure** for `x ⇝ y if s(x) ⇝ y` at the normal form `a`: the set store runs for
  ever, and no weak correspondence into it relates `a` to its image. -/
  infiniteClosure : type_of% @Premises.Saturation.Controls.grow_diverges
  /-- **Positive control for the stuttering point**: the clause `a ⇝ a` is hosted on the set-store step at the point
  where a firing that takes an atom and whose result is the state is a step, with `a` related to its image. -/
  selfLoopHosted : type_of% @Premises.Saturation.Controls.cycle_hosted
  /-- **Negative control at the other point**: where no firing whose result is the state is a step, the image of `a`
  has no step, so no weak correspondence relates `a`, which moves, to it. -/
  selfLoopStuck : type_of% @Premises.Saturation.Controls.cycle_stuck
  /-- **Positive control at the source**: hosting `a ⇝ b` and `c ⇝ y if a ⇝ y`, the one call from `c` is `a`. -/
  oneCall : type_of% @Premises.Tabling.Controls.calls_from_c
  /-- **Positive control**: the tables of the same two clauses are finite at every term. -/
  tablesFinite : type_of% @Premises.Tabling.Controls.askA_finiteTables
  /-- **Negative control at the source**: `x ⇝ y if s(x) ⇝ y` calls `sⁿ(a)` from `a` for every `n ≥ 1`, so its tables at
  `a` are infinite. -/
  callsInfinite : type_of% @Premises.Tabling.Controls.grow_not_finiteTables
  /-- **Finitely many calls do not follow from finite instances and answers**: a seeded clause whose question's input
  nothing binds calls its relation at every value. -/
  callsIndependent : type_of% @Premises.Tabling.Controls.unmoded_tables
  /-- **Finitely many instances do not follow from finite calls and answers**: a condition that holds at every value
  passes infinitely many instances of one call with one answer. -/
  instancesIndependent : type_of% @Premises.Tabling.Controls.choice_tables
  /-- **Finitely many answers do not follow from finite calls and instances**: a clause whose output nothing binds
  answers its one call at every value. -/
  answersIndependent : type_of% @Premises.Tabling.Controls.free_tables
  /-- **Calls that descend give finite tables at every term**: the relations seeded and asked by hosted clauses lie in
  a part whose asks, at instances whose earlier goals hold, descend in a well-founded order, over a module of settled
  relations closed under their asks whose calls are finite; the clauses of the part and the hosted ones are moded and
  test finitely valued conditions. -/
  descent : type_of% @Premises.Descent.finiteTables_of_descent
  /-- **Descent is sufficient, not necessary**: the clause that asks its own call has finite tables at every term, and
  no well-founded order makes it descend. -/
  descentSufficient : type_of% @Premises.Descent.Controls.loop_finiteTables
  /-- The clause that asks its own call admits no descent. -/
  descentNotNecessary : type_of% @Premises.Descent.Controls.loop_no_descent
  /-- **A decidable check of descent**: ranks of relations, parts of inputs along argument paths, and linear size facts
  that bound an output by an input; a passing check gives finite tables at every term. -/
  check : type_of% @Premises.DescentCheck.finiteTables_of_check
  /-- **The check is local**: it reads only the clauses of the relations it concerns. -/
  checkLocal : type_of% @Premises.DescentCheck.callsDescend_of_covered
  /-- **A passing check saturates the run rule by rule**, when the settled calls are finite. -/
  perRuleCheck : type_of% @Premises.DescentCheck.perRule_saturates_of_check
  /-- **The library of unification has finite calls**, relations 7 to 16: telling apart, substituting, the occurs
  check and pairing by the check, solving in the order of Martelli and Montanari — in every program with only the
  library's clauses there, when the condition that tells names apart is finitely valued and holds only of different
  rows. -/
  unification : type_of% @Premises.UnificationTables.library_callFinite
  /-- **A check that passes with the library settled saturates the compiled run rule by rule**, at every term. -/
  compiledCheck : type_of% @Premises.UnificationTables.perRule_saturates_of_libraryCheck
  /-- **Positive control for parts**: a count that moves one from its first argument to its second passes the check on
  the first argument. -/
  countPasses : type_of% @Premises.DescentCheck.Controls.count_check
  /-- **Negative control for parts**: on the whole input the count does not pass. -/
  countNeedsPath : type_of% @Premises.DescentCheck.Controls.count_needs_path
  /-- **Negative control for size facts**: a walk whose ask reads an earlier output passes only with a fact bounding
  that output. -/
  walkNeedsFact : type_of% @Premises.DescentCheck.Controls.walk_needs_fact
  /-- **Negative control for solving**: an elimination does not pass the check by parts, since its descent is in the
  number of unknowns. -/
  eliminateNotChecked : type_of% @Premises.UnificationTables.Controls.eliminate_not_checked
  /-- **Levels of clauses**: a call is ranked one above the highest level of a clause whose input it may match, then by
  the part of its input at a path chosen per relation and level; a passing check gives finite tables at every term. -/
  levels : type_of% @Premises.ClauseLevels.finiteTables_of_levelCheck
  /-- **The check by ranks is the case of one level per relation.** -/
  ranksAreLevels : type_of% @Premises.ClauseLevels.levelCheck_of_descentCheck
  /-- **Stages**: calls compared stage by stage, each stage a level and a path per clause; a question descends when it
  is smaller at some stage and no larger at every stage before it. A passing check gives finite tables at every term. -/
  stages : type_of% @Premises.ClauseStages.finiteTables_of_stagesCheck
  /-- **The level check is the case of one stage.** -/
  levelsAreStages : type_of% @Premises.ClauseStages.stagesCheck_of_levelCheck
  /-- **A staged check that passes with the library settled saturates the compiled run rule by rule**, at every
  term. -/
  compiledStages : type_of% @Premises.ClauseStages.perRule_saturates_of_libraryStagesCheck
  /-- **Positive control for levels**: equality asked of a comparison that recurses on both arguments passes the level
  check. -/
  compareLevels : type_of% @Premises.ClauseLevels.Controls.eqByCompare_levelCheck
  /-- **Negative control for ranks**: the same program fails the check by ranks for every fact, rank, path and set of
  relations, since the question of equality is as large as its call. -/
  compareNeedsLevels : type_of% @Premises.ClauseLevels.Controls.eqByCompare_fails
  /-- **Positive control for levels**: a quantified premise inside another, over a list the outer one holds, passes the
  level check. -/
  nestedLevels : type_of% @Premises.ClauseLevels.Controls.nested_levelCheck
  /-- **Negative control for ranks**: the nested quantified premises fail the check by ranks for every choice. -/
  nestedNeedsLevels : type_of% @Premises.ClauseLevels.Controls.nested_fails
  /-- **Positive control for stages**: a counter that falls on the way to `go` and stays on the way back passes with two
  stages. -/
  fuelStages : type_of% @Premises.ClauseStages.Controls.fuel_stagesCheck
  /-- **Negative control for levels**: the counter fails the level check for every choice. -/
  fuelNeedsStages : type_of% @Premises.ClauseStages.Controls.fuel_levelFails
  /-- **A call that reaches itself admits no descent**, through calls of the relations that descend. -/
  cycle : type_of% @Premises.DescentLimits.no_descent_of_cycle
  /-- **Negative control, a cycle**: division by repeated subtraction asks itself at a zero divisor, so it fails the
  staged check for every fact, list of stages and set of relations. -/
  zeroDivisor : type_of% @Premises.DescentLimits.Controls.divide_stagesFails
  /-- **Negative control, growth**: calls fed by answers that grow have infinite tables. -/
  growingCalls : type_of% @Premises.DescentLimits.Controls.feed_not_finiteTables
  /-- **Negative control, a generator**: one call answered by every numeral has infinite tables. -/
  generator : type_of% @Premises.DescentLimits.Controls.count_not_finiteTables
  /-- **Weighted stages**: calls compared by linear measures, in which a label has a weight, so a question may have more
  constructors than its call and still be smaller. A check that passes with the library settled saturates the compiled run
  rule by rule, at every term. -/
  weightedStages : type_of% @Premises.WeightedStages.perRule_saturates_of_libraryWeightedCheck
  /-- **The staged check is a case of the weighted one**, with the sizes of parts as its measures. -/
  stagesAreWeighted : type_of% @Premises.WeightedStages.weightedCheck_of_stagesCheck
  /-- **Positive control for weights**: a question with one constructor more than its call passes the weighted check. -/
  twiceWeighted : type_of% @Premises.WeightedStages.Controls.twice_weightedCheck
  /-- **Negative control for stages**: the same program fails the staged check for every choice. -/
  twiceNeedsWeights : type_of% @Premises.WeightedStages.Controls.twice_stagesFails
  /-- **Finitely many calls by bounded sizes**: a check that bounds the sizes of the calls saturates the compiled run rule
  by rule, at every term, even where a call reaches itself. -/
  boundedCalls : type_of% @Premises.BoundedCalls.perRule_saturates_of_libraryFiniteCallsCheck
  /-- **Positive control for bounded calls**: division by repeated subtraction has finite tables at every term, a zero
  divisor included, though it asks itself there. -/
  divideFinite : type_of% @Premises.BoundedCalls.Controls.divide_finiteTables
  /-- **Negative control for bounded calls**: calls fed by growing answers fail the check for every choice. -/
  feedNotBounded : type_of% @Premises.BoundedCalls.Controls.feed_finiteCallsFails
  /-- **Saturation where some relations are never asked**: with those relations set aside, the check gives saturation at the
  terms from which they are never called. -/
  unasked : type_of% @Premises.BoundedCalls.perRule_saturates_of_unasked
  /-- **Saturation is exactly finitely many calls** where each clause has finitely many answers for a call: the run
  saturates at a term exactly when finitely many calls are made from it. -/
  exactCalls : type_of% @Premises.FiniteCalls.perRule_saturates_iff_of_libraryAnswersCheck
  /-- **Positive control for exact calls**: at a symbol the one call is the term itself, so the tables are finite. -/
  exactCallsSymbol : type_of% @Premises.FiniteCalls.Controls.feed_finiteTables_symbol
  /-- **Negative control for exact calls**: the same program makes infinitely many calls from a compound term. -/
  exactCallsInfinite : type_of% @Premises.FiniteCalls.Controls.feed_calls_infinite
  /-- **The run at a term in one world, a move replacing it whole.** Class: the same clauses, on the store of nested
  worlds. The rules that do not take the current term fire inside the world; a rule that takes it is a rule of the
  parent, taking the whole world and making a new one that holds only what the move made. The run is an operational
  correspondence with the moves. -/
  nestedHosting : type_of% @Premises.NestedPerRule.nestedCorrespondence
  /-- **A move leaves nothing of its instance.** Every firing keeps the run at its term or makes one move, and after a
  move the state is exactly the image of the new term: one world holding the one atom of the current term. -/
  nestedMoveIsImage : type_of% @Premises.NestedPerRule.moved_is_image
  /-- **Every move is a run to the image** of the new term. -/
  nestedForward : type_of% @Premises.NestedPerRule.nested_forward
  /-- **Strict at the flat end**: when every hosted clause asks nothing and nothing is seeded, the nested hosting is a
  strict weak correspondence, as the flat one is. -/
  nestedDirectStrict : type_of% @Premises.NestedPerRule.nestedDirectWeak_strict
  /-- **The firings of the replacing rule set**, from a root holding one world of atoms: a quiet firing rewrites the
  atoms inside; a replacing firing leaves one world with exactly the atoms the move made. -/
  replacingFirings : type_of% @Nested.fires_oneWorld_iff.{0, 0}
  /-- **Negative, the flat store**: a flat rule set whose firings from a start beside any extra atoms all end at the
  same atoms has no firing from that start. -/
  flatNeverReplaces : type_of% @Nested.flat_never_replaces.{0, 0}
  /-- **Negative, bounded flat rules**: flat instances that take and read at most `k` atoms have no firing that drops
  more than `k` copies of an atom the result does not hold. -/
  flatBoundedNeverReplaces : type_of% @Nested.flat_bounded_never_replaces.{0, 0}
  /-- **Positive control**: after the move `f(a) ⇝ f(b)` by the rule that asks, the nested state is the image of
  `f(b)`. -/
  nestedLeavesNothing : type_of% @Premises.NestedPerRule.Controls.nested_reaches_image
  /-- **Negative control**: on the flat store every bag at `f(b)` reached from the image of `f(a)` still holds an atom
  of the instance. -/
  flatKeepsInstance : type_of% @Premises.NestedPerRule.Controls.flat_keeps_instance

/-- **The route through the emitted evaluator.** A presentation with an evaluation declaration whose rewrites are
premise-free, whose constructors are ordinary or bind one name (`EvaluationMachineLowering.BindingSource.MixedSource`),
and whose rules preserve the sort at the focus (`EvaluationMachineLowering.BindingSource.mixedRunCheck`) is emitted as a
module. The module's reference step, and the commits of its derived evaluator on the transform step, realize the source
step of the declaration (`Control.AuthoredEvaluation.SourceStep`), which is also the source of the evaluation-contexts
entry, so the two entries meet there. The class is evaluation contexts with binders. The evaluator's code is reflected:
an equation of the store, issued at a data occurrence, is selected from the reflected bank and fires as the original
firing. Each field is one theorem; its documentation names its class and the observation it preserves. -/
structure EvaluatorEntry : Prop where
  /-- **Reachability with readback, values and inevitability on the emitted module.** Class: evaluation contexts with
  unary binders. The machine is emitted and its module read; from the load of a term of a declared sort, the states
  that the module's reference step reaches are exactly the wires of the typed nodes the machine reaches; it reaches the
  wire of a value exactly when the source step reaches that value; and a property of values is inevitable for the
  source exactly when its wires are inevitable for the module. -/
  runs : type_of% @EvaluationMachineLowering.BindingSource.mixed_runs
  /-- **Inevitability over the commit executions on the transform step.** Class: the same, through a term output of the
  derived evaluator. From every state that reads as the current atom of the loaded term, every physical execution of
  the evaluator's clauses, finite and maximal or infinite and productive, hits the encoding of a value with a property
  exactly when the source inevitably reaches such a value. The loaded current atom is the only condition on the
  target. -/
  mustCommits : type_of% @EvaluationMachineLowering.BindingSource.TermOutput.source_must_commits
  /-- **Separation: a stored equation is no rule atom.** Class: the equations of the evaluator's store. Under every
  encoding of frames, the clause decoder reads no stored equation as a clause: an equation has two children and a rule
  atom ten fields. -/
  notRule : type_of% @EvaluationWirePaths.CodeReflection.equation_is_not_rule
  /-- **Order and multiplicity of the reflected code.** Class: the same. The entries decoded from the reflected bank are
  the issued receipts whose declarations are readable, each at its issue ordinal, in issue order and with their
  multiplicity. -/
  entries : type_of% @EvaluationWirePaths.CodeReflection.entries_exact
  /-- **Authority of a reflected firing at its code occurrence.** Class: evaluation contexts with ordinary constructors
  and first-order rows, at an issue of a stored equation at a data occurrence. The issued proposal is admitted and
  rewrites only that occurrence, to the encoding of the result. For every read and write policy, its issue gives that
  world exactly when the write at the data port is permitted, and its entry is visible and issued exactly when the
  declaration is readable and the write is permitted. -/
  history : type_of% @EvaluationWirePaths.CodeReflection.named_history
  /-- **Returned values, both ways, on the emitted evaluator of recursive data.** Class: evaluation by a declared
  strategy over closed equation-free programs, whose guest steps may branch and diverge. Under the checks of a closed
  query, the reach query of the emitted module confirms a proposed value at some depth and fuel exactly when the source
  strategy evaluates the term to that value; a completed negative answer excludes every finite source derivation of it;
  and the machine checked is the one emitted. The observation is the support of returned values, without order or
  multiplicity. -/
  returnedValues : type_of% @EvaluationStructuralValues.Physical.public_convergence
  /-- **Entering an emitted frame agrees with the source controller.** Class: guarded evaluation by a declared strategy
  with closed premises, at an active constructor whose declared visits the machine realizes. From the wire of the
  evaluation state, the successors on the reference step are exactly the wires of the controller's successors: the
  target takes the operand of the first declared visit and saves the same frame. -/
  frameEntry : type_of% @ClosedPremises.Reference.Frames.entry_agreement
  /-- **Resuming a saved frame agrees with the source controller.** Class: the same, at a returning frame. Every
  target firing on it has the successor the authored controller computes: the next declared visit, in either direction
  between operand positions, or the reconstruction of the parent after the last visit. -/
  frameResume : type_of% @ClosedPremises.Reference.Frames.resume_agreement
  /-- **An ordinary root keeps every proof occurrence.** Class: an installed root whose rows pair one to one with the
  guest's candidate rules. Its menu, read as named receipts, is the list of the guest's proof occurrences at the root,
  in source order; an empty guest menu stays empty, with no closed-return clause needed. -/
  rootOrdinary : type_of% @ClosedPremises.Reference.ordered_ordinary_root
  /-- **Every target root firing is accounted for in source declaration order.** Class: every root linked by an
  installed service. The menu of the root, read as named receipts, is the guest's root results: the proof occurrences in
  declaration order, duplicate child proofs kept as distinct elements, and on an empty guest menu the one unchanged
  return as the only administrative receipt. -/
  rootOrdered : type_of% @ClosedPremises.Installation.Installed.ordered_root

/-- **A scoped rule at one live root.** On any binding signature with a head presentation, a declaration
(`EvaluationScopedRootRule.Rule`) gives the rigid shape around a source port, the binding arguments with which its one
metavariable captures the body at the port, and the use of that metavariable beneath a destination context. Its source
meaning is defined from the declaration alone (`EvaluationScopedRootRule.Contracts`): the term has the declared shape
around the port, the port lies under at least one constructor, the body there matches the capture, and the result is
the use instantiated at the body, placed in the destination context. The entry is about one step: a contraction is one
firing at the root, whose destination is built in private. One firing is one publication, but checking the rigid shape
and computing the replacement may read the whole root, and every firing rechecks the object at the live root and the
consistency of the knowledge gathered so far.

The fields keep five things apart, each checked on its own:
* the theorems of the class of declarations;
* the single-body class read from module text: `EvaluationAuthoredScopedRule.compile` takes a module library, a module
  and an evaluation strategy, keeps every rule ordinal at every sort it can have, and builds exactly when each is
  premise-free and has one captured and one used body; its machine fires at the port the strategy selects, and its
  events name the source ordinal and the firing;
* a guest schema written by hand, kept as an instance;
* the refusal of the directional compiler;
* the difference between the addressed route and the bare one: equal stored contents issue the same clause with the
  same answer, and only the physical read tells their occurrences apart. A route whose states are bare terms
  identifies the results of equal siblings; the addressed route keeps the port that fired. -/
structure ScopedRootEntry : Prop where
  /-- **Issue is the source meaning.** Class: every declaration of the fragment, on any binding signature. The
  executable issue returns a ticket whose result is `t` exactly when the source contracts the term to `t`. -/
  issue : type_of% @EvaluationScopedRootRule.results_exact
  /-- **The issued clause fires at the root.** Class: the same. In a store where the root occurrence is live and labelled
  by the encoding of the term, under a write grant at the root, the issued clause fires on the transform step: it reads
  the body at the checked port, the root's label becomes the encoding of the result, and the knowledge gains the two
  reads. -/
  fires : type_of% @EvaluationScopedRootRule.publish
  /-- **The commit is exact.** Class: the same. The dispatcher admits the issued proposal, and for every write policy
  its issue returns the one updated store when the write at the root is permitted and nothing otherwise. -/
  commit : type_of% @EvaluationScopedRootRule.commit_exact
  /-- **The guest schema at one live root.** Not the class: a schema written by hand for one guest. For every two
  supplied name terms the issuer computes the guest's result from a store whose only live label is the start, and the
  returned clause fires there. -/
  guestOneRoot : type_of% @EvaluationMachineLowering.BindingSource.CompoundTransfer.one_root
  /-- **The guest schema fires once.** Not the class: the same guest. The start's issue gives the expected result, and
  the same declaration applied to that result is refused. -/
  guestOnce : type_of% @EvaluationMachineLowering.BindingSource.CompoundTransfer.issues_compound
  /-- **The directional compiler emits no clause for a constructed use** (negative control). Class: every rewrite rule
  with a binding declaration that does not read by capture and gives an occurrence it produces an argument built by a
  constructor. -/
  noDirectionalClause : type_of% @EvaluationMachineLowering.BindingSource.CompoundUse.no_directional_clause
  /-- **A valid language with a constructed use is answered by its reference step.** The guest language with a
  constructed name argument validates, its one rule fails the directional check, and its reference step from the start
  produces exactly the constructed name. -/
  languageAnswers : type_of% @EvaluationMachineLowering.BindingSource.CompoundUse.compound_source
  /-- **The same language is refused by the declared compiler.** Its declared compilation is refused, while its start
  and its result are well sorted. -/
  languageRefused : type_of% @EvaluationMachineLowering.BindingSource.CompoundUse.backend_refuses
  /-- **The scan of a module keeps every ordinal.** Class: every language. Its rows build exactly when every rule has
  a sort and, at every sort it can have, is premise-free with both sides elaborated in the single-body shape; a row
  that is not covered rejects the build. -/
  authoredCoverage : type_of% @EvaluationAuthoredScopedRule.buildRows_iff
  /-- **A row read from module text is the source contraction.** Class: the single-body class. Each tree the row
  returns is the readback of a contraction of the source relation on the reified input, and each such contraction's
  readback is returned. -/
  authoredRun : type_of% @EvaluationAuthoredScopedRule.Program.run_exact
  /-- **The row agrees with the original raw rule.** Class: rules of the original single-body syntax. On every
  reifiable closed input, the row returns exactly the reducts of the raw contextual matches of the rule. -/
  authoredRaw : type_of% @EvaluationAuthoredScopedRule.Program.single_run_iff_raw
  /-- **Every event of the machine names its origin.** Class: every compiled module. An event occurs exactly when the
  strategy selects a redex and a row fires there on the object read from the term; the event carries that row's source
  ordinal and sort. -/
  authoredEvents : type_of% @EvaluationAuthoredScopedRule.Compiled.event_origin
  /-- **What each firing rechecks of the knowledge**: the accumulated equations hold in the ground model. -/
  authoredRecheck : type_of% @EvaluationAuthoredScopedRule.consistent_iff
  /-- **Equal contents, distinct occurrences.** On the evaluator's route, two equal stored equations issue the same
  clause with the same answer, and their physical reads differ. -/
  equalContents : type_of% @EvaluationStoredEquation.Controls.equal_clause_distinct_event

/-- **The entry of structural congruence.** A soup presentation has a bag former with its unit, a similarity on
terms and reactions that take and make members. Its source is defined from the presentation alone (`Soup.soupSource`):
closed terms of the soup sort, equal when they have the same soup, the multiset of the similarity classes of their
members, a step being one reaction on soups, as in a chemical abstract machine. Under three criteria on a presentation
with a syntactic similarity this is rewriting at the root modulo the bag laws. Every presentation in the class
(`Soup.Presentation.Admissible`, six conditions) is hosted by its compiled program: heating and clearing are silent and
lower a potential, the firing of a reaction is observed, and the compiled program adds no infinite run. Five of the six
conditions are necessary for any weak correspondence that relates a term to its initial state, by a witness that
violates the condition alone; the sixth is necessary for the reading relation. Every presentation the recognizer
accepts derives, over its term signature, to an admissible presentation, so the derived program hosts its soup
semantics. The parallel composition of an accepted definition is a space (`Soup.own_of_accepted`): the classes of its
terms and the classes of its spaces of atoms have the same steps and the same runs, up to the equations of the
definition. Prefix CCS is hosted from its language definition,
through a functional bisimulation from its semantics modulo its equations to the soup semantics, which is finer, and
the classes hosted are exactly those of its sorted closed processes; the hosting of the reflective calculus is
recovered from the compiler's theorem by read-back, with the relation, observation and potential of the calculus's own
hosting. Its rounds are hosted too: after a common prefix of heating, the rounds of pairwise apart communications of
the compiled program are the selections of source redexes, a decidable criterion says when the pairing on a balanced
channel does not change the final bag, and two maximum pairings can end in different bags. Two independent reactions
interchange on the compiled step: after one common heating, two compiled firings with apart takes and makes commute, the
two orders end with the same occurrences under the same grounded labels, and their results are related by an
isomorphism of states that exchanges the two fresh declaration blocks, keeps every equation with its multiplicity, and
carries any continuation of one order to the other with the same firings. This is a square of actual firings and an
isomorphism of their results, not yet the preservation of interchange in a transport of the step that the bag entry
records. The target is the step of the compiled program over contextual terms with knowledge, so the entry has no axis
point. -/
structure StructuralCongruenceEntry : Type 1 where
  /-- **The hosting** of every presentation in the class by its compiled program. -/
  hosting : type_of% @Soup.soupHosting
  /-- **State structure**: a state hosts a source state when it holds the soup of one of its terms: every solution of
  its knowledge labels each occurrence by a term similar to one value, and the members of the values are the soup. -/
  state : ∀ {S} (P : Soup.Presentation S) (admissible : P.Admissible) {a s},
    (hosting P admissible).related a s ↔ P.Hosts a s
  /-- **The initial state of a term**, one occurrence labelled by it with no knowledge, hosts the state of the term. -/
  initial : type_of% @Soup.soupHosting_initial
  /-- **Every source state is hosted.** -/
  everyState : type_of% @Soup.hosts_every_state
  /-- **No new infinite run**: from a state that hosts a source state with no infinite run, every run ends. -/
  terminates : type_of% @Soup.soupHosting_terminates
  /-- **Heating and clearing are silent**, and lower the potential. -/
  silent : type_of% @Soup.Presentation.Admissible.administration_silent
  /-- **The firing of a reaction is observed** as one source step. -/
  observed : type_of% @Soup.Presentation.Admissible.reaction_observed
  /-- **Every source step is answered** by silent firings and one firing of a reaction. -/
  answered : type_of% @Soup.Presentation.Admissible.step_answered
  /-- **Parallel composition is the tensor of states**, for every two states. -/
  parallel : type_of% @Soup.Presentation.parallel_is_tensor
  /-- **Negative control**: with the initial state of a term as the relation, parallel composition is not the
  tensor. -/
  parallelControl : type_of% @Soup.Presentation.initial_not_tensor
  /-- **No firing is spent on a bag law.** -/
  absorbs : type_of% @Soup.Presentation.absorbs_bag_laws
  /-- **Negative control**: with the initial state of a term as the relation, the bag laws are not absorbed. -/
  absorbsControl : type_of% @Soup.Presentation.initial_not_absorbs
  /-- **A heated state holds no residue.** -/
  noResidue : type_of% @Soup.Presentation.Admissible.heated_holds_no_residue
  /-- **Every source state has a heated state** that hosts it. -/
  heated : type_of% @Soup.Presentation.Admissible.held_without_residue
  /-- **Negative control**: the initial state of the unit holds residue. -/
  residueControl : type_of% @Soup.Presentation.unit_holds_residue
  /-- **The class for a syntactic similarity**: every sort has a closed term, every taken member is headed by a former
  other than the bag and the unit, and every unknown of a made member is rigid in a taken member. -/
  syntactic : type_of% @Soup.Presentation.admissible_of_syntactic
  /-- **The class for a similarity that respects the bag former**, such as the reflective calculus's. -/
  respectsBag : type_of% @Soup.Presentation.RespectsBag.admissible
  /-- **The source is rewriting at the root modulo the bag laws**, for a syntactic similarity and reactions that take
  members. -/
  modulo : type_of% @Soup.Presentation.step_iff_congruent
  /-- **Equal soups are the congruence of the bag laws**, for a syntactic similarity. -/
  congruent : type_of% @Soup.Presentation.soup_eq_iff_congruent
  /-- **Every sort needs a closed term**: over a sort with none, no weak correspondence relates a term to its initial
  state. -/
  inhabitedNeeded : type_of% @Soup.Presentation.not_related_of_empty_sort
  /-- **The taken terms must be members**: a reaction that takes the unit violates this condition alone and is not
  hosted. -/
  takesMembersNeeded : type_of% @Soup.Witness.takesUnit_not_hosted
  /-- **The made members must be determined by the taken ones**: a reaction that makes an unknown no taken member binds
  violates this condition alone and is not hosted. -/
  determinedNeeded : type_of% @Soup.Witness.makesUnknown_not_hosted
  /-- **Similar terms must have the same members**: a similarity that identifies the unit with a bag of two members is
  not hosted. -/
  membersAlikeNeeded : type_of% @Soup.Witness.membersUnlike_not_hosted
  /-- **Similar terms must have the same weight**: a similarity that identifies a member with the bag of it is not
  hosted. -/
  weightAlikeNeeded : type_of% @Soup.Witness.weightUnlike_not_hosted
  /-- **Heating must be determined, for the reading relation**: a similarity that identifies two orders of a bag of two
  members has no weak correspondence whose relation is the reading. -/
  heatReading : type_of% @Soup.Witness.heatUnlike_no_reading_correspondence
  /-- **Prefix CCS from its language definition**: a weak correspondence from its semantics modulo its equations to the
  program compiled from its derived presentation. -/
  ccs : type_of% @Soup.Ccs.languageHosting
  /-- **A run of prefix CCS**: from the initial state of `a.0 | ā.0`, silent firings and one firing reach a state that
  hosts and shows the class of `0`. -/
  ccsRun : type_of% @Soup.Ccs.language_run
  /-- **The soup semantics is finer than the language's**: the language's equations apply under a prefix and the bag
  laws do not, so one class of the language is two soup states. -/
  finer : type_of% @Soup.Ccs.arranged_two_states
  /-- **Negative control: a shared process unknown.** For a reaction whose two taken members share a process unknown,
  the language steps where the soup semantics does not, so no functional bisimulation reads one as the other. -/
  sharedNotRead : type_of% @Soup.Ccs.shared_not_read_back
  /-- **Negative control: an accepted reaction that takes the unit** is not hosted. -/
  idleNotHosted : type_of% @Soup.Ccs.derivedIdle_no_hosting
  /-- **The reflective calculus**: its hosting is recovered from the compiler's theorem by read-back, with the same
  relation and observation. -/
  rho : type_of% @Soup.rhoHosting_of_compiler
  /-- **The hosting carried by read-back is the calculus's own**, in relation, observation and potential on every
  hosted pair. -/
  rhoPotential : type_of% @Soup.rhoHostingOfCompiler_eq
  /-- **Rounds of the reflective calculus**: from a state that represents a closed process, heating reaches a state at
  which the rounds of pairwise apart ready communications are exactly the selections of source redexes, with their
  inputs taken, their outputs made and the rest kept. -/
  rhoRounds : type_of% @Soup.RhoOccurrenceAlignment.compiled_snapshot_iff
  /-- **When the pairing does not matter**: for a family of senders and receivers on a balanced channel, every pairing
  is realized by a round, and a decidable check holds exactly when all pairings end in the same bag. -/
  rhoPairing : type_of% @Soup.RhoOccurrenceAlignment.Pairings.hosted
  /-- **Negative control: two maximum pairings can end in different bags**, from one state, with no larger round
  there. -/
  rhoPairingControl : type_of% @Soup.RhoOccurrenceAlignment.Controls.maximum_not_deterministic
  /-- **Every accepted presentation derives to an admissible one**, over a lexicon of a first-order signature whose
  formers have distinct names, with no dropped quote, and whose sorts all have closed terms. -/
  derived : type_of% @Soup.derive_admissible
  /-- **Over its term signature**, every presentation the recognizer accepts derives to an admissible presentation. -/
  derivedTerm : type_of% @Soup.termLexicon_admissible
  /-- **The derived program hosts the presentation read from the definition**, for every accepted language over its term
  signature. -/
  derivedHosting : type_of% @Soup.termHosting
  /-- **The parallel composition of every accepted definition is a space.** -/
  space : type_of% @Soup.own_of_accepted
  /-- **The terms of the definition and its spaces of atoms are one theory**, up to its equations, -/
  spaceClasses : type_of% @Soup.OwnSteps.classes
  /-- with the same runs. -/
  spaceRuns : type_of% @Soup.OwnSteps.runs_iff
  /-- **Positive example**: the ρ-calculus of `Rho.module`. -/
  spaceRho : type_of% @Soup.OwnSteps.Rho.same_theory
  /-- **Negative control**: a presentation with a reaction that takes a bare unknown of the soup sort is never
  admissible; an instance at the unit takes no member. -/
  bareNotAdmissible : type_of% @Soup.Presentation.not_admissible_of_bare
  /-- **Negative control**: as read, the reaction `{p, ...rest} ~> {p, ...rest}` on soups, in which `p` is one member, is
  not hosted; the unit has no reaction, while the compiled rule fires at it for ever. -/
  bareNotHosted : type_of% @Soup.Ccs.derivedAny_not_hosted
  /-- **The classes hosted for prefix CCS are exactly those of its sorted closed processes.** -/
  ccsSorted : type_of% @Soup.Ccs.hosted_iff_admissible
  /-- **Independent reactions are two compiled firings that commute.** When a state holds the taken members of two
  source reaction instances side by side, silent firings reach one state with two enabled compiled firings of those
  instances whose takes and makes are apart; each order reaches the source successors, and the observations still tell
  which occurrences each firing took. -/
  interchange : type_of% @ScopedBagInterchange.independent_reactions
  /-- **The residual of an apart firing stays enabled** after the other firing, with its original reaction, grounding
  and occurrences: no sibling with an equal value is chosen instead, and no made member is taken. -/
  interchangeResidual : type_of% @ScopedBagInterchange.residual
  /-- **The square on the compiled step**: both orders of two apart firings are steps, and they end with the same
  present occurrences, each with the same grounded label. -/
  interchangeSquare : type_of% @ScopedBagInterchange.square
  /-- **The two ends read alike**: under any solutions of their knowledge, the readings of a live occurrence at the two
  ends are similar. -/
  interchangeReadings : type_of% @ScopedBagInterchange.square_readings
  /-- **Positive control: two communications of the reflective calculus.** Two distinct receivers, whose continuation
  is open in both binders of the input, interchange with their two senders and keep their distinct instantiated
  continuations. -/
  interchangeRho : type_of% @ScopedBagInterchange.Controls.rho_two_selected_deliveries
  /-- **Negative control: one receiver twice.** Two communications that take the same receiver both fire first, but
  they are not apart, and after the first the second is not enabled. -/
  interchangeSameReceiver : type_of% @ScopedBagInterchange.Controls.rho_same_receiver_refuses
  /-- **The isomorphism of the two ends** on the compiled step: it exchanges the two fresh declaration blocks, renames
  no occurrence, and equates the knowledge. It does not itself claim that either residual is admitted. -/
  exchange : type_of% @ScopedBagInterchange.squareIso
  /-- **The isomorphism keeps every label**, symbolically, before any assignment of the unknowns. -/
  exchangeLabels : type_of% @ScopedBagInterchange.squareIso_labels
  /-- **The whole equation list is carried**, duplicates included; only the order of the two blocks of match equations
  can change. -/
  exchangeEquations : type_of% @ScopedBagInterchange.square_equations
  /-- **The two ends have the same models**, through the exchange of the declaration blocks. -/
  exchangeModels : type_of% @ScopedBagInterchange.square_models
  /-- **Negative control: the exchange is needed.** Read with one assignment and no exchange, the two ends give
  different payloads at the same occurrence. -/
  exchangeNeeded : type_of% @ScopedBagInterchange.Controls.rho_identity_confuses_fresh_bindings
  /-- **Exchanging two blocks of fresh declarations** is an isomorphism of contextual frames that fixes the entry frame
  and keeps the arity of each declaration. -/
  declarationExchange : type_of% @RuleSyntax.Contextual.DeclarationExchange.iso
  /-- **A continuation of one order is a continuation of the other**: an actual suffix of the compiled run after one
  order is played back after the other, with the same selections and observations. -/
  continuation : type_of% @ScopedBagInterchange.continueAfterExchange
  /-- **Playback across a live isomorphism**, for every program over contextual terms: the given run is replayed
  firing by firing, not replaced by a search for another run with equal results. -/
  follow : type_of% @RuleSyntax.FrameContinuation.follow.{0}
  /-- **Admission is the same across a live isomorphism**: a firing is admitted at one state exactly when its image is
  admitted at the other. -/
  liveAdmits : type_of% @RuleSyntax.FrameContinuation.LiveIso.admits_iff.{0}
  /-- **Live isomorphisms compose**, keeping the multiplicity of every equation. -/
  liveTrans : type_of% @RuleSyntax.FrameContinuation.LiveIso.trans
  /-- **Reindexing a firing along an isomorphism of frames keeps its admission**: unsolved information does not become
  an authorization. -/
  reindexAdmits : type_of% @RuleSyntax.FrameReindex.admits_iff.{0}
  /-- **The result of a reindexed firing is the reindexed result.** -/
  reindexResult : type_of% @RuleSyntax.FrameReindex.result.{0}

/-- **The delivery of an original native return.** A producer issues a completed answer or a request for host work; a
request is a transfer only when the producer exposed a terminal continuation and the receiver can retire its ownership.
An observer compares the receipt at issue with the receipt at acceptance, without running the payload. A bounded
observer keeps only the latest occupant of an address: it may lose a verdict, and a different occupant licenses none.
These are theorems about delivery alone, kept apart from the proofs of a body's alternatives (the ordered roots of the
evaluator route). An accepted delivery is not evidence that the alternatives of the call are exhausted, and nothing here
claims exhaustion after a cut. -/
structure NativeDeliveryEntry.{u, v} : Prop where
  /-- **The bounded observer earns its verdicts.** After any history of issues and acceptances from an empty observer,
  every verdict the bounded receipt book gives is the verdict of the full book. -/
  verdict : type_of% @Mettapedia.Machines.NativeCallDeliveryAudit.history_verdict.{u}
  /-- **An accepted delivery is its issue**: the observer accepts exactly when the receipt issued at the audit key is
  unconsumed, names the delivered receipt, and expects the delivered role. -/
  agreement : type_of% @Mettapedia.Machines.NativeCallDeliveryAudit.agreement_exact.{u}
  /-- **An accepted delivery reads the branch it was issued on**: in any later log, the ancestry of the delivered branch
  is the ancestry of the issued branch in the log of the issue. -/
  ancestry : type_of% @Mettapedia.Machines.NativeCallDeliveryAudit.accepted_ancestry.{v, u}
  /-- **Negative control: the same branch with another ticket** gets no verdict, while the transfer issued at that
  address is accepted. -/
  otherTicket : type_of% @Mettapedia.Machines.NativeCallDeliveryAudit.Controls.identical_branch_different_ticket
  /-- **Negative control: no transfer without ownership.** A terminal request for host work whose receiver cannot
  retire its ownership is refused as a transfer. -/
  noOwnership : type_of% @Mettapedia.Machines.NativeCallDeliveryAudit.Controls.terminal_without_ownership_is_not_transfer
noncomputable def flatRoot : FlatRootEntry where
  rows := fun relEnv _ _ compiled => FlatRoot.rowsWeak relEnv compiled
  hosting := fun relEnv _ _ compiled => FlatRoot.stepWeak relEnv compiled
  strict := fun _ _ _ compiled => FlatRoot.stepWeak_strict compiled
  state := fun _ _ _ compiled _ _ => FlatRoot.stepWeak_related_iff compiled
  wholeFootprint := fun _ _ _ compiled _ _ related g admitted =>
    FlatRoot.footprint_eq_present compiled related g admitted
  noResidue := fun _ _ _ compiled _ _ related => FlatRoot.no_residue compiled related
  equationsRefused := FlatRoot.compile_refuses_equations
  sorted := fun compiled free env sortedRows _ legal _ rootCompiled =>
    ⟨_, SourceSemantics.rootSortedWeak_strict compiled free env sortedRows legal rootCompiled,
      fun _ _ => SourceSemantics.rootSortedWeak_related_iff compiled free env sortedRows legal rootCompiled⟩
  axis := fun _ => axisPoint _

/-- The entry of bag rewriting. -/
noncomputable def bag : BagEntry where
  rows := fun relEnv _ _ compiled => Bag.rowsWeak relEnv compiled
  hosting := fun relEnv _ _ compiled => Bag.stepWeak relEnv compiled
  strict := fun _ _ _ compiled => Bag.stepWeak_strict compiled
  state := fun _ _ _ compiled _ _ => Bag.stepWeak_related_iff compiled
  union := fun _ _ _ compiled => Bag.parallelIsUnion compiled
  matchedFootprint := fun _ _ _ compiled _ _ related g admitted => Bag.footprint_matched compiled related g admitted
  noResidue := fun _ _ _ compiled _ _ related => Bag.no_residue compiled related
  interchange := fun _ _ _ compiled _ _ _ independent _ hosts =>
    BagInterchange.preservesInterchange compiled independent hosts
  rootNotUniform := fun code par => Bag.oneRow_not_parallelIsUnion code par
  axis := fun _ => axisPoint _

/-- The entry of rewriting with query premises. -/
def queries : QueryEntry where
  rows := fun moded dataRows carried compiled => Queries.rowsWeak moded dataRows carried compiled
  hosting := fun O _ _ _ _ _ _ _ moded dataRows carried compiled => Queries.stepWeak O moded dataRows carried compiled
  strict := fun O _ _ _ _ _ _ _ moded dataRows carried compiled =>
    Queries.stepWeak_strict O moded dataRows carried compiled
  state := fun O _ _ _ _ _ _ _ moded dataRows carried compiled _ _ =>
    Queries.stepWeak_related_iff O moded dataRows carried compiled
  existing := fun O _ _ _ _ _ _ _ moded dataRows carried compiled _ _ =>
    Queries.stepWeak_related_iff_existing O moded dataRows carried compiled
  wholeFootprint := fun O _ _ _ _ _ _ _ moded dataRows carried compiled _ _ related g admitted =>
    Queries.footprint_eq_present O compiled
      ((Queries.stepWeak_related_iff O moded dataRows carried compiled).mp related).2 g admitted
  noResidue := fun moded dataRows carried compiled _ _ related =>
    Queries.no_residue moded dataRows carried compiled related
  equationsRefused := Queries.compile_refuses_equations
  axis := fun _ _ _ => axisPoint _

/-- The entry of binders and substitution. -/
def binders : BinderEntry where
  hosting := Binders.weak
  strict := Binders.weak_strict
  state := fun Γ _ _ => Binders.weak_related_iff Γ
  initial := Binders.weak_initial
  growth := fun Γ _ _ _ related transition => Binders.growth Γ related transition

/-- The entry of restriction. -/
def restriction : RestrictionEntry where
  hosting := Restriction.correspondence
  state := fun _ _ _ => Iff.rfl
  initial := fun closed unreplicated => Restriction.initial_related closed unreplicated
  notStrict := Restriction.not_strict
  union := Restriction.parallelIsUnion
  equations := Restriction.absorbsEquations
  interchange := fun related => Restriction.store_preservesInterchange related
  ledgerResidue := fun related => Restriction.ledger_residue_iff related
  rigid := fun cold apart => Restriction.no_step_of_apart cold apart

/-- The entry of nested soups. -/
noncomputable def nestedSoups : NestedSoupsEntry where
  hosting := Nested.Ambients.correspondence
  state := fun _ _ _ => Iff.rfl
  initial := Nested.Ambients.initial_related
  notStrict := Nested.Ambients.not_strict
  equations := Nested.Ambients.absorbsEquations
  union := Nested.Ambients.parallelIsUnion
  sharedLedger := Nested.Ambients.Controls.shared_ledger
  membrane := Nested.Fires.within
  locality := Nested.fires_iff_position
  commuteInside := Nested.commute_inside
  commuteHereInside := Nested.commute_here_inside
  flat := Nested.fires_flat_iff
  crossingNeverFires := Nested.crossing_never_fires
  flatCrossingFires := Nested.flat_crossing_fires
  openOpenEnter := Nested.Readiness.worlds_open_open_enter
  locatedEntryWaits := Nested.Readiness.located_entry_waits
  divideFires := Nested.divide_fires
  copiesNeedFirings := Nested.copies_need_firings
  discardFires := Nested.discard_fires
  discardWhole := Nested.discard_whole
  flatNeverDiscards := Nested.flat_never_discards
  flatNeverAnnouncesEmpty := Nested.flat_never_announces_empty
  entryNeedsBoundary := Nested.Boundaries.entry_needs_boundary
  noTestWithoutBoundaries := Nested.Boundaries.no_test_without_boundaries
  realizesUnique := Nested.Boundaries.realizes_unique

/-- The entry of replication. -/
def replication : ReplicationEntry where
  hosting := Replication.correspondence
  state := fun _ _ _ => Iff.rfl
  initial := fun closed => Replication.initial_related closed
  notStrict := Replication.not_strict
  union := Replication.parallelIsUnion
  equations := Replication.absorbsEquations
  keys := Replication.absorbsKeys
  coarser := Replication.key_strictly_coarser
  unfoldFree := fun related => Replication.unfold_free related
  oneFiring := fun related => Replication.replicated_one_firing related
  footprint := fun server output x y z R k o => Replication.mem_footprint_replication server output x y z R k o
  interchange := fun related => Replication.clients_preserveInterchange related
  separating := fun aPublic T => Replication.Unfolding.separation_two_clients aPublic T
  unfoldingNotHosted := fun aPublic W _ holding => Replication.Unfolding.not_hosted aPublic W holding
  ledgerResidue := fun related => Replication.ledger_residue_iff related
  serverResidue := fun related => Replication.duplicate_server_residue related
  rigid := fun cold apart => Replication.no_step_of_apart cold apart

/-- The entry of read-only rules. -/
def readOnly : ReadOnlyEntry where
  hosting := fun timing pure => ReadOnly.correspondence timing pure
  strict := fun timing pure => ReadOnly.strict timing pure
  state := fun timing pure _ _ => ReadOnly.related_iff timing pure
  stepIff := fun timing pure _ _ ground => ReadOnly.step_iff timing pure ground
  noTakes := fun pure rows bag yes => ReadOnly.no_takes pure rows bag yes
  interchange := fun timing pure _ _ _ ground one other => ReadOnly.target_subcommutative timing pure ground one other
  quiescent := fun timing pure _ _ ground run => ReadOnly.quiescent_iff timing pure ground run
  outcomesAgree := fun slots first second firstTiming secondTiming pure sites covers _ _ _ ground leftRun rightRun
      leftEnd rightEnd leftUnique rightUnique =>
    SetStoreSyntax.completed_outcomes_agree slots first second firstTiming secondTiming pure sites covers ground
      leftRun rightRun leftEnd rightEnd leftUnique rightUnique
  union := fun related related' composable => ReadOnly.parallelIsUnion related related' composable
  stuttering := fun _ _ pure => SetStoreSyntax.disciplinedStepWith_taking_iff_of_no_takes fun rule inP =>
    (pure rule inP).noTake
  noResidue := fun related => ReadOnly.no_residue related
  cannotReadAbsence := fun absent present => ReadOnly.Controls.cannot_read_absence absent present

/-- The demand route. -/
def demand : DemandEntry where
  hosting := fun emitted env envRows data _ legal O _ _ =>
    DemandRoute.compileAt_may (O := O) emitted env envRows data legal
  represents := by
    intros
    exact Iff.rfl
  notWeak := fun emitted env _ O _ _ C _ accessible _ at_ =>
    DemandRoute.compileAt_not_weak (O := O) emitted env C accessible at_
  normalForm := DemandRoute.Controls.normal_form_not_weak
  bagNeverQuiesces := by
    intro R program index c found θ bag demanded later run
    exact DemandSaturation.bag_never_terminal found demanded run
  sameRows := by
    intro R program bag row
    exact DemandSaturation.mem_closure_iff DemandSaturation.demand_readOnly
  saturates := by
    intro R program bag sound relation x demanded rows run terminal y
    exact DemandSaturation.terminal_answers sound demanded run terminal
  finishesIffFinite := fun _ _ _ => SetStoreClosure.exists_terminal_iff_finite _ _
  finishes := DemandSaturation.Controls.terminates
  notUniform := fun _ _ _ _ ⟨_, _, _, _, atFirst, atSecond, meet⟩ union =>
    DemandRun.union_at_no_row atFirst atSecond _ (union atFirst atSecond meet)
  residue := fun _ _ _ _ at_ more => DemandRun.atRow_holdsResidue at_ more
  cost := fun computed _ _ _ other => DemandRun.move_costs_eight (DemandRun.compile_asksFirst computed) other
  noInterchange := fun _ _ _ _ _ moded T _ _ at_ _ _ other₁ other₂ =>
    DemandRun.demandRun_preserves_no_interchange moded T at_ other₁ other₂
  axis := fun _ _ _ => axisPoint _

/-- The route rule by rule. -/
def perRule : PerRuleEntry where
  hosting := fun emitted env envRows data _ legal O _ _ =>
    Premises.Compiler.compileAt_perRule_may (O := O) emitted env envRows data legal
  represents := by
    intros
    exact Iff.rfl
  universal := fun _ seeded => Premises.PerRule.composedRules_nil seeded
  direct := fun member isStep _ asks _ holds context sort =>
    Premises.Compiler.perRule_direct member isStep asks holds context sort
  quiet := fun free _ _ _ unmatched next => Premises.Compiler.perRule_quiet free unmatched next
  flat := fun direct covers => Premises.PerRule.directWeak_strict direct covers
  sorted := fun emitted env envRows data _ legal free asks O _ _ =>
    Premises.FirstOrder.compileAt_perRule_strict_of (O := O) emitted env envRows data legal free asks
  firstOrder := Premises.FirstOrder.asksNothing_of_firstOrder
  beyondFirstOrder := Premises.FirstOrder.Controls.sameDepth_asksNothing
  rootFirstOrder := Premises.FirstOrder.flatRoot_rules
  startsEverywhere := fun inTop found context sort x => Premises.Compiler.stepMove_starts inTop found context sort x

/-- The entry of reduction in evaluation contexts. -/
def evaluationContexts : EvaluationContextsEntry where
  decided := EvaluationContexts.admitted_iff
  licence := EvaluationContexts.context_iff_lowered
  contraction := EvaluationContexts.contracts_iff
  firing := EvaluationContexts.fired_iff_step
  hosting := EvaluationContexts.hosting
  strict := EvaluationContexts.hosting_strict
  state := EvaluationContexts.hosting_related_iff
  write := EvaluationContexts.settled_write
  noResidue := EvaluationContexts.no_residue
  flatRoot := EvaluationContexts.top_flatRoot
  rawStops := EvaluationContexts.Controls.no_raw_hosting
  readiness := EvaluationContexts.Controls.policy_does_not_express_readiness
  valuesNotFinite := EvaluationContexts.values_not_finitely_presented

/-- The entry of rewriting with step premises. -/
noncomputable def premises : PremisesEntry where
  hosting := Premises.Saturation.compileAt_perRule_setStore
  rows := Premises.Saturation.compileAt_perRule_set
  stepIff := ComputedConditions.disciplinedStepWith_taking_iff
  composed := Premises.Saturation.setWeak
  readOnly := Premises.Saturation.setStep_iff_closureStep
  stops := Premises.Saturation.runs_stop
  normal := Premises.Saturation.terminal_normal
  answers := Premises.Saturation.terminal_answers
  necessary := Premises.Saturation.finite_of_weak
  necessaryAtStep := Premises.Saturation.finite_of_setStoreWeak
  exact := Premises.Saturation.hosted_iff_saturates
  tables := Premises.Tabling.closure_eq_tables
  tabling := Premises.Tabling.saturates_iff
  privateReturns := Premises.ClauseCalls.returns_iff_derives
  privateDemand := Premises.ClauseCalls.returns_iff_demand_answer
  privateTables := Premises.ClauseCalls.returns_iff_table_answer
  productiveReturns := Premises.ProductiveCalls.returns_iff_grounded_calls
  productiveDemand := Premises.ProductiveCalls.returns_iff_demand_answer
  certificateReturn := Premises.CertificateCalls.replay_arrow
  outputsBound := Premises.Tabling.finiteTables_iff_of_outputs
  hostedIffTables := Premises.Tabling.hosted_iff_finiteTables
  diverges := Premises.Saturation.diverges
  residue := Premises.Saturation.atSet_holdsResidue
  quiesces := Premises.Saturation.Controls.c_reaches_b
  bagForever := Premises.Saturation.Controls.bag_runs_forever
  infiniteClosure := Premises.Saturation.Controls.grow_diverges
  selfLoopHosted := Premises.Saturation.Controls.cycle_hosted
  selfLoopStuck := Premises.Saturation.Controls.cycle_stuck
  oneCall := Premises.Tabling.Controls.calls_from_c
  tablesFinite := Premises.Tabling.Controls.askA_finiteTables
  callsInfinite := Premises.Tabling.Controls.grow_not_finiteTables
  callsIndependent := Premises.Tabling.Controls.unmoded_tables
  instancesIndependent := Premises.Tabling.Controls.choice_tables
  answersIndependent := Premises.Tabling.Controls.free_tables
  descent := Premises.Descent.finiteTables_of_descent
  descentSufficient := Premises.Descent.Controls.loop_finiteTables
  descentNotNecessary := Premises.Descent.Controls.loop_no_descent
  check := Premises.DescentCheck.finiteTables_of_check
  checkLocal := Premises.DescentCheck.callsDescend_of_covered
  perRuleCheck := Premises.DescentCheck.perRule_saturates_of_check
  unification := Premises.UnificationTables.library_callFinite
  compiledCheck := Premises.UnificationTables.perRule_saturates_of_libraryCheck
  countPasses := Premises.DescentCheck.Controls.count_check
  countNeedsPath := Premises.DescentCheck.Controls.count_needs_path
  walkNeedsFact := Premises.DescentCheck.Controls.walk_needs_fact
  eliminateNotChecked := Premises.UnificationTables.Controls.eliminate_not_checked
  levels := Premises.ClauseLevels.finiteTables_of_levelCheck
  ranksAreLevels := Premises.ClauseLevels.levelCheck_of_descentCheck
  stages := Premises.ClauseStages.finiteTables_of_stagesCheck
  levelsAreStages := Premises.ClauseStages.stagesCheck_of_levelCheck
  compiledStages := Premises.ClauseStages.perRule_saturates_of_libraryStagesCheck
  compareLevels := Premises.ClauseLevels.Controls.eqByCompare_levelCheck
  compareNeedsLevels := Premises.ClauseLevels.Controls.eqByCompare_fails
  nestedLevels := Premises.ClauseLevels.Controls.nested_levelCheck
  nestedNeedsLevels := Premises.ClauseLevels.Controls.nested_fails
  fuelStages := Premises.ClauseStages.Controls.fuel_stagesCheck
  fuelNeedsStages := Premises.ClauseStages.Controls.fuel_levelFails
  cycle := Premises.DescentLimits.no_descent_of_cycle
  zeroDivisor := Premises.DescentLimits.Controls.divide_stagesFails
  growingCalls := Premises.DescentLimits.Controls.feed_not_finiteTables
  generator := Premises.DescentLimits.Controls.count_not_finiteTables
  weightedStages := Premises.WeightedStages.perRule_saturates_of_libraryWeightedCheck
  stagesAreWeighted := Premises.WeightedStages.weightedCheck_of_stagesCheck
  twiceWeighted := Premises.WeightedStages.Controls.twice_weightedCheck
  twiceNeedsWeights := Premises.WeightedStages.Controls.twice_stagesFails
  boundedCalls := Premises.BoundedCalls.perRule_saturates_of_libraryFiniteCallsCheck
  divideFinite := Premises.BoundedCalls.Controls.divide_finiteTables
  feedNotBounded := Premises.BoundedCalls.Controls.feed_finiteCallsFails
  unasked := Premises.BoundedCalls.perRule_saturates_of_unasked
  exactCalls := Premises.FiniteCalls.perRule_saturates_iff_of_libraryAnswersCheck
  exactCallsSymbol := Premises.FiniteCalls.Controls.feed_finiteTables_symbol
  exactCallsInfinite := Premises.FiniteCalls.Controls.feed_calls_infinite
  nestedHosting := Premises.NestedPerRule.nestedCorrespondence
  nestedMoveIsImage := Premises.NestedPerRule.moved_is_image
  nestedForward := Premises.NestedPerRule.nested_forward
  nestedDirectStrict := Premises.NestedPerRule.nestedDirectWeak_strict
  replacingFirings := Nested.fires_oneWorld_iff
  flatNeverReplaces := Nested.flat_never_replaces
  flatBoundedNeverReplaces := Nested.flat_bounded_never_replaces
  nestedLeavesNothing := Premises.NestedPerRule.Controls.nested_reaches_image
  flatKeepsInstance := Premises.NestedPerRule.Controls.flat_keeps_instance

/-- The route through the emitted evaluator. -/
theorem evaluator : EvaluatorEntry where
  runs := EvaluationMachineLowering.BindingSource.mixed_runs
  mustCommits := EvaluationMachineLowering.BindingSource.TermOutput.source_must_commits
  notRule := EvaluationWirePaths.CodeReflection.equation_is_not_rule
  entries := EvaluationWirePaths.CodeReflection.entries_exact
  history := EvaluationWirePaths.CodeReflection.named_history
  returnedValues := EvaluationStructuralValues.Physical.public_convergence
  frameEntry := ClosedPremises.Reference.Frames.entry_agreement
  frameResume := ClosedPremises.Reference.Frames.resume_agreement
  rootOrdinary := ClosedPremises.Reference.ordered_ordinary_root
  rootOrdered := ClosedPremises.Installation.Installed.ordered_root

/-- A scoped rule at one live root. -/
theorem scopedRoot : ScopedRootEntry where
  issue := EvaluationScopedRootRule.results_exact
  fires := EvaluationScopedRootRule.publish
  commit := EvaluationScopedRootRule.commit_exact
  guestOneRoot := EvaluationMachineLowering.BindingSource.CompoundTransfer.one_root
  guestOnce := EvaluationMachineLowering.BindingSource.CompoundTransfer.issues_compound
  noDirectionalClause := EvaluationMachineLowering.BindingSource.CompoundUse.no_directional_clause
  languageAnswers := EvaluationMachineLowering.BindingSource.CompoundUse.compound_source
  languageRefused := EvaluationMachineLowering.BindingSource.CompoundUse.backend_refuses
  authoredCoverage := EvaluationAuthoredScopedRule.buildRows_iff
  authoredRun := EvaluationAuthoredScopedRule.Program.run_exact
  authoredRaw := EvaluationAuthoredScopedRule.Program.single_run_iff_raw
  authoredEvents := EvaluationAuthoredScopedRule.Compiled.event_origin
  authoredRecheck := EvaluationAuthoredScopedRule.consistent_iff
  equalContents := EvaluationStoredEquation.Controls.equal_clause_distinct_event

/-- The entry of structural congruence. -/
noncomputable def structuralCongruence : StructuralCongruenceEntry where
  hosting := Soup.soupHosting
  state := fun _ _ => Iff.rfl
  initial := Soup.soupHosting_initial
  everyState := Soup.hosts_every_state
  terminates := Soup.soupHosting_terminates
  silent := Soup.Presentation.Admissible.administration_silent
  observed := Soup.Presentation.Admissible.reaction_observed
  answered := Soup.Presentation.Admissible.step_answered
  parallel := Soup.Presentation.parallel_is_tensor
  parallelControl := Soup.Presentation.initial_not_tensor
  absorbs := Soup.Presentation.absorbs_bag_laws
  absorbsControl := Soup.Presentation.initial_not_absorbs
  noResidue := Soup.Presentation.Admissible.heated_holds_no_residue
  heated := Soup.Presentation.Admissible.held_without_residue
  residueControl := Soup.Presentation.unit_holds_residue
  syntactic := Soup.Presentation.admissible_of_syntactic
  respectsBag := Soup.Presentation.RespectsBag.admissible
  modulo := Soup.Presentation.step_iff_congruent
  congruent := Soup.Presentation.soup_eq_iff_congruent
  inhabitedNeeded := Soup.Presentation.not_related_of_empty_sort
  takesMembersNeeded := Soup.Witness.takesUnit_not_hosted
  determinedNeeded := Soup.Witness.makesUnknown_not_hosted
  membersAlikeNeeded := Soup.Witness.membersUnlike_not_hosted
  weightAlikeNeeded := Soup.Witness.weightUnlike_not_hosted
  heatReading := Soup.Witness.heatUnlike_no_reading_correspondence
  ccs := Soup.Ccs.languageHosting
  ccsRun := Soup.Ccs.language_run
  finer := Soup.Ccs.arranged_two_states
  sharedNotRead := Soup.Ccs.shared_not_read_back
  idleNotHosted := Soup.Ccs.derivedIdle_no_hosting
  rho := Soup.rhoHosting_of_compiler
  rhoPotential := Soup.rhoHostingOfCompiler_eq
  rhoRounds := Soup.RhoOccurrenceAlignment.compiled_snapshot_iff
  rhoPairing := Soup.RhoOccurrenceAlignment.Pairings.hosted
  rhoPairingControl := Soup.RhoOccurrenceAlignment.Controls.maximum_not_deterministic
  derived := Soup.derive_admissible
  derivedTerm := Soup.termLexicon_admissible
  derivedHosting := Soup.termHosting
  space := Soup.own_of_accepted
  spaceClasses := Soup.OwnSteps.classes
  spaceRuns := Soup.OwnSteps.runs_iff
  spaceRho := Soup.OwnSteps.Rho.same_theory
  bareNotAdmissible := Soup.Presentation.not_admissible_of_bare
  bareNotHosted := Soup.Ccs.derivedAny_not_hosted
  ccsSorted := Soup.Ccs.hosted_iff_admissible
  interchange := ScopedBagInterchange.independent_reactions
  interchangeResidual := ScopedBagInterchange.residual
  interchangeSquare := ScopedBagInterchange.square
  interchangeReadings := ScopedBagInterchange.square_readings
  interchangeRho := ScopedBagInterchange.Controls.rho_two_selected_deliveries
  interchangeSameReceiver := ScopedBagInterchange.Controls.rho_same_receiver_refuses
  exchange := ScopedBagInterchange.squareIso
  exchangeLabels := ScopedBagInterchange.squareIso_labels
  exchangeEquations := ScopedBagInterchange.square_equations
  exchangeModels := ScopedBagInterchange.square_models
  exchangeNeeded := ScopedBagInterchange.Controls.rho_identity_confuses_fresh_bindings
  declarationExchange := RuleSyntax.Contextual.DeclarationExchange.iso
  continuation := ScopedBagInterchange.continueAfterExchange
  follow := RuleSyntax.FrameContinuation.follow
  liveAdmits := RuleSyntax.FrameContinuation.LiveIso.admits_iff
  liveTrans := RuleSyntax.FrameContinuation.LiveIso.trans
  reindexAdmits := RuleSyntax.FrameReindex.admits_iff
  reindexResult := RuleSyntax.FrameReindex.result

/-- The delivery of an original native return, apart from the proofs of a body's alternatives. -/
theorem nativeDelivery.{u, v} : NativeDeliveryEntry.{u, v} where
  verdict := Mettapedia.Machines.NativeCallDeliveryAudit.history_verdict
  agreement := Mettapedia.Machines.NativeCallDeliveryAudit.agreement_exact
  ancestry := Mettapedia.Machines.NativeCallDeliveryAudit.accepted_ancestry
  otherTicket := Mettapedia.Machines.NativeCallDeliveryAudit.Controls.identical_branch_different_ticket
  noOwnership := Mettapedia.Machines.NativeCallDeliveryAudit.Controls.terminal_without_ownership_is_not_transfer

/-- **The limits of structural hosting** (`Hosting.Limits`): a computable weak hosting decides its source, the may grade
is needed on an accepted presentation, and the uniform translations are the hostings where parallel composition is
union, each limit with a witness for each of its hypotheses. -/
theorem limits.{u, v, w} : Hosting.Limits.{u, v, w} := Hosting.Limits.limits

/-- **Control: disjoint stores meet**, the images of two different rows, so the demand route's union fails for
disjoint stores too; the composability of all pairs gives `DemandRun.demandRun_not_parallelIsUnion`. -/
theorem disjoint_stores_meet (R : Relations) (program : List Clause) :
    ∃ x y first second, AtRow R program x first ∧ AtRow R program y second ∧ Disjoint first second :=
  ⟨.sym 0, .sym 1, _, _, DemandRun.atRow_image (.sym 0), DemandRun.atRow_image (.sym 1), by
    rw [Multiset.disjoint_singleton, Multiset.mem_singleton]
    decide⟩

/-! ## The index -/

/-- **The entry type of a source class**: its entry structure. -/
def SourceClass.Entry : SourceClass → Type 1
  | .flatRoot => FlatRootEntry
  | .bag => BagEntry
  | .binders => BinderEntry
  | .queries => QueryEntry
  | .restriction => RestrictionEntry
  | .nestedSoups => NestedSoupsEntry
  | .replication => ReplicationEntry
  | .readOnly => ReadOnlyEntry
  | .evaluationContexts => EvaluationContextsEntry
  | .premises => PremisesEntry
  | .structuralCongruence => StructuralCongruenceEntry

/-- **The index**: the entry of every source class. -/
noncomputable def entry : (c : SourceClass) → c.Entry
  | .flatRoot => flatRoot
  | .bag => bag
  | .binders => binders
  | .queries => queries
  | .restriction => restriction
  | .nestedSoups => nestedSoups
  | .replication => replication
  | .readOnly => readOnly
  | .evaluationContexts => evaluationContexts
  | .premises => premises
  | .structuralCongruence => structuralCongruence

#print axioms axisPoint
#print axioms stepSystem_eq
#print axioms flatRoot
#print axioms bag
#print axioms queries
#print axioms binders
#print axioms restriction
#print axioms nestedSoups
#print axioms replication
#print axioms readOnly
#print axioms demand
#print axioms perRule
#print axioms evaluationContexts
#print axioms premises
#print axioms evaluator
#print axioms scopedRoot
#print axioms structuralCongruence
#print axioms nativeDelivery
#print axioms limits
#print axioms disjoint_stores_meet
#print axioms entry

end Mettapedia.GSLT.Compilation.Hosting.Index
