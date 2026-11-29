import Mettapedia.GSLT.Compilation.Uniform.TypedEquations
import Mettapedia.GSLT.Compilation.Uniform.TotalityControls

/-!
# The compiled run modulo the equations: the ρ-calculus and CCS

The uniform compiler compiles a presentation's grammar, rules and equations into one program. Its run moves the row of
a term at a place by a step, or by an equation step at a place inside the term (`TypedEquations.compiledMove_iff`). On
the authored ρ-calculus, compiled as `clausesOf rho []`, the run is exactly the sorted GSLT of ρ at the processes: its
steps modulo its structural congruence, the equation `QuoteDrop` (`@(*N) = N`, at names) and the laws of parallel
composition. On CCS it is the sorted GSLT of its canonical presentation, which the compiler reads; the reference step
reads a presentation only through its rules (`step_iff_of_rewrites`), so CCS and its canonical presentation take the
same steps.

* **The instance.** ρ types its redexes at the processes (`TypedCorrespondenceProcessCalculi.rho_typesRedexesOn`);
  `QuoteDrop` is read plainly (`rho_readPlainly`), so it is read on object terms there and chooses no name; and the one
  binder of ρ, the name a receive binds, is of no collection type, so the contexts with no variable of a collection
  type are closed under the binders of every place (`rho_bindersClosed`). `QuoteDrop` fires at places of sort `Name`
  inside processes; the place's sort need not be one at which the steps are read.
* **The theorem** (`rho_compiledGSLT`). From the row of a process, in a context with no variable of a collection type,
  the compiled run moves exactly to the rows of the processes that a sorted step or a sorted equation step either way
  reaches; and the run reaches the row of a process `t` from that of `s` exactly when `t` is reachable from `s` in the
  sorted GSLT of ρ at the processes, its rewrites followed by an equivalence of its equations. ρ is well-formed and
  compilable, so the reachability also follows from totality (`rho_wellFormed_reach`, by
  `Totality.wellFormed_reach_iff`).

**Positive: communication modulo `QuoteDrop`.** `{@(*@0)?.0, @0!(0)}` receives on `@(*@0)` and sends on `@0`, names
equal only modulo `QuoteDrop`. In the sorted GSLT it rewrites to `{0}`, and the compiled run reaches the row of `{0}`
from its row, by an equation move at the receive's channel and a step move (`quoteDrop_communicates`).

**Negative: different channels do not communicate.** `{@0?.0, @(@0?.0)!(0)}` receives and sends on different names. No
sorted step leaves it, so every move of the run from its row is an equation move (`apartExchange_no_step`); and no
process equal to it modulo the equations communicates, so the run reaches only those processes
(`ApartChannelsControls.apartExchange_never_communicates`).

**Negative: an ill-sorted intermediate is excluded.** ρ does not type its redexes at bags of names
(`rho_untyped_at_nameBags`), so the per-sort statements exclude that sort. In ρ with the step `@(*n) ~> n` of names,
the raw step from the bag of names `{@(*@0)}` to `{@0}` binds the process variable of `ParCong` to a name: it is no
sorted step, the bag is no process, and the compiled run from the row of any process never reaches its row
(`dropBag_excluded`), as the run passes only through rows of processes (`TypedEquations.compiledReach_rows`).

**CCS** (`ccs_compiledGSLT`). The compiler refuses the authored equations of CCS at the restriction exchange, whose
binders carry display names (`ccs_refused`), and compiles its canonical presentation, which has the authored grammar and
rules (`ccsCanonical_authored`, `ccs_step_iff`). Its four equations are read plainly, and the run is the sorted GSLT at
the processes. The restriction exchange is read by the capture convention there: its erased sides are one pattern
(`ccs_exchange_capture`). **Positive:** no step leaves `ν a. {ν x. a.0, ~a.0}`; scope extrusion makes it
`ν a. ν x. {a.0, ~a.0}`, which reacts, and the run reaches the reduct (`extrusion_reacts`). **Negative:** `{a.0, ~b.0}`
over two names takes no step (`apartGuards_no_step`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt applyRuleUsing premisesUsing
  premiseStepUsing mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises_language_independent)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step ReferenceProfile ruleAligned contextualStep_iff_step)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationInstance SortedEquationContextStep
  representationCompatible_of_not_binder)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves)
open DemandRules (premiseRelations freeNames)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (rho procSort nameSort nameBag parCong parCong_matches_names)
open TypedCorrespondenceProcessCalculi (rho_valid rho_choice rho_aligned rho_typesRedexesOn rho_typesRedexesAt
  nameZero exchange quotedDrop dropBag rhoNames rhoNames_valid rhoNames_choice rhoNames_aligned
  rhoNames_typesRedexesOn dropBag_raw_step dropBag_no_sortedStep typesRedexesOn_proc ccs ccs_aligned)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## Terms that take no step, and steps that read only the rules -/

/-- A term no rule of a presentation matches takes no step at any depth. -/
theorem unmatched_rewriteAt {language : LanguageDef} {t : Pattern}
    (unmatched : ∀ rule ∈ language.rewrites, matchPattern rule.left t = []) (fuel : Nat) :
    rewriteAt (engineBasePremises RelationEnv.empty) language fuel t = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      simp only [rewriteAt]
      exact List.flatMap_eq_nil_iff.mpr fun rule member => by simp [applyRuleUsing, unmatched rule member]

/-- **A term that every rule matches only through a congruence on a stuck term takes no step**: each rule matching it
has the one premise `S ~> T`, with `S` bound to a term of `stuck`, and no term of `stuck` takes a step. -/
theorem congruences_rewriteAt {language : LanguageDef} {t : Pattern} {stuck : List Pattern}
    (matched : ∀ rule ∈ language.rewrites, ∀ bindings ∈ matchPatternForRule language rule t,
      rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧ applyBindings bindings (.fvar "S") ∈ stuck)
    (stepless : ∀ value ∈ stuck, ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) language fuel value = [])
    (fuel : Nat) : rewriteAt (engineBasePremises RelationEnv.empty) language fuel t = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      simp only [rewriteAt]
      refine List.flatMap_eq_nil_iff.mpr fun rule member => ?_
      unfold applyRuleUsing
      refine List.flatMap_eq_nil_iff.mpr fun bindings found => ?_
      obtain ⟨premises, inside⟩ := matched rule member bindings found
      obtain ⟨value, source, stuckValue⟩ : ∃ value, applyBindings bindings (.fvar "S") = value ∧ value ∈ stuck :=
        ⟨_, rfl, inside⟩
      simp [premises, premisesUsing, premiseStepUsing, source, stepless value stuckValue fuel]

/-- A term that takes no step at any depth has no sorted step at any sort. -/
theorem no_sortedStep_of_rewriteAt {language : LanguageDef} {free : FreeTypeContext} {t : Pattern}
    (stepless : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) language fuel t = [])
    {bound : List TypeExpr} {type : TypeExpr} {target : Pattern} :
    ¬ SortedStep (engineBasePremises RelationEnv.empty) language free bound type t target := by
  intro sorted
  obtain ⟨fuel, step⟩ := step_of_sortedStep sorted
  have member := mem_rewriteAt_iff_stepAt.mpr step
  rw [stepless fuel] at member
  cases member

/-- **The contextual step reads a presentation only through its rules**: the engine's base evaluator, the matcher of a
rule and its applier read no presentation. -/
theorem rewriteAt_of_rewrites (relEnv : RelationEnv) {first second : LanguageDef}
    (same : first.rewrites = second.rewrites) (fuel : Nat) (source : Pattern) :
    rewriteAt (engineBasePremises relEnv) first fuel source =
      rewriteAt (engineBasePremises relEnv) second fuel source := by
  have premise : ∀ (recursiveStep : Pattern → List Pattern) (premise : Premise) (bindings : Bindings),
      premiseStepUsing (engineBasePremises relEnv) first recursiveStep bindings premise =
        premiseStepUsing (engineBasePremises relEnv) second recursiveStep bindings premise := by
    intro recursiveStep premise
    induction premise with
    | forAll _ _ _ bodySame =>
        intro bindings
        simp only [premiseStepUsing]
        congr 1
        funext inner
        exact bodySame inner
    | _ => intro bindings; simp only [premiseStepUsing, engineBasePremises_language_independent relEnv first second]
  have premises : ∀ (recursiveStep : Pattern → List Pattern) (premiseList : List Premise) (bindings : Bindings),
      premisesUsing (engineBasePremises relEnv) first recursiveStep premiseList bindings =
        premisesUsing (engineBasePremises relEnv) second recursiveStep premiseList bindings := by
    intro recursiveStep premiseList
    induction premiseList with
    | nil => intro _; rfl
    | cons head tail inductionHypothesis =>
        intro bindings
        simp only [premisesUsing, premise recursiveStep head bindings]
        congr 1
        funext middle
        exact inductionHypothesis middle
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel inductionHypothesis =>
      have inner : rewriteAt (engineBasePremises relEnv) first fuel =
          rewriteAt (engineBasePremises relEnv) second fuel := funext inductionHypothesis
      simp only [rewriteAt, same, inner, applyRuleUsing, matchPatternForRule_eq_syntactic, premises,
        applyBindingsForRule]

/-- **The reference step reads a presentation only through its rules**: two presentations with the same rules, read by
the capture convention, take the same reference steps. -/
theorem step_iff_of_rewrites (relEnv : RelationEnv) {first second : LanguageDef}
    (same : first.rewrites = second.rewrites) (profile : ReferenceProfile first) {source target : Pattern} :
    Step relEnv first source target ↔ Step relEnv second source target := by
  have secondProfile : ReferenceProfile second := fun rule member => profile rule (by rw [same]; exact member)
  rw [← contextualStep_iff_step relEnv first profile, ← contextualStep_iff_step relEnv second secondProfile]
  constructor
  · rintro ⟨fuel, step⟩
    refine ⟨fuel, mem_rewriteAt_iff_stepAt.mp ?_⟩
    rw [← rewriteAt_of_rewrites relEnv same fuel source]
    exact mem_rewriteAt_iff_stepAt.mpr step
  · rintro ⟨fuel, step⟩
    refine ⟨fuel, mem_rewriteAt_iff_stepAt.mp ?_⟩
    rw [rewriteAt_of_rewrites relEnv same fuel source]
    exact mem_rewriteAt_iff_stepAt.mpr step

/-- **The body of a binder constructor is a place under its binder**: in a term `c(λ. body)` of a constructor `c` whose
first parameter binds a `domain` in a `codomain`, typed in `bound`, the body is a place of sort `codomain` in
`domain :: bound`. -/
theorem binderBody_typed {language : LanguageDef} {label : String} {domain codomain : TypeExpr}
    (declared : ∀ rule ∈ language.terms, rule.label = label →
      rule.params.head?.bind parameterType? = some (.arrow domain codomain))
    {bound : List TypeExpr} {type : TypeExpr} {body : Pattern}
    (typed : HasType language FreeTypeContext.empty bound (.apply label [.lambda none body]) type) :
    TypedAt language FreeTypeContext.empty body (.apply label [] (.lambda none .hole) []) bound type
      (domain :: bound) codomain := by
  obtain ⟨rule, member, labelIs, ordinary, sort, arguments⟩ := hasType_apply_inversion typed
  have spine := arguments
  generalize parametersIs : rule.params = parameters at spine
  cases spine with
  | cons _ expectedIs bodyTyped _ =>
      have parameterIs := declared rule member labelIs.symm
      rw [parametersIs] at parameterIs
      simp only [List.head?_cons, Option.bind_some] at parameterIs
      obtain rfl := Option.some.inj (expectedIs.symm.trans parameterIs)
      cases bodyTyped with
      | lambda inner =>
          have selected : TypedAt language FreeTypeContext.empty body (.apply rule.label [] (.lambda none .hole) [])
              bound (.base rule.category) (domain :: bound) codomain :=
            .application (beforeParams := []) member ordinary arguments parametersIs rfl expectedIs
              (.lambda (.here inner))
          rw [← labelIs, ← sort] at selected
          exact selected

/-! ## ρ modulo `QuoteDrop` -/

/-- **`QuoteDrop`, ρ's one equation, is read plainly**: aligned both ways, premise-free, with one name on both sides
and no rest. -/
theorem rho_readPlainly : ∀ e ∈ rho.equations, EquationReadPlainly e := by decide_cbv

/-- **ρ reads its equation on object terms at the processes**, over the contexts with no variable of a collection
type. -/
theorem rho_onObjects : EquationsOnObjects [] rho (collectionFreeContexts FreeTypeContext.empty) {procSort} :=
  onObjects_of_readPlainly rho_readPlainly

/-- **The binders of ρ are of no collection type**: a receive binds a name. So the contexts with no variable of a
collection type are closed under the binders of every place of a process. -/
theorem rho_bindersClosed : BindersClosed rho procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

/-- **The compiled run of ρ is its sorted GSLT at the processes.** ρ compiles, with its equation `QuoteDrop`; in every
context with no variable of a collection type, a move of the compiled run from the row of a process is exactly a move
of the sorted GSLT, a sorted step or a sorted equation step either way, to the row of a process; and the run reaches the
row of a process `t` from the row of a process `s` exactly when the rewrites of the sorted GSLT reach from `s` a process
equivalent to `t` modulo its equations. -/
theorem rho_compiledGSLT : ∃ program, clausesOf rho [] = .ok program ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm rho bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty rho) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm rho bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty rho bound procSort s t) ∧
      ∀ s t : ObjectTerm rho bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) rho bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) rho bound procSort).r u t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf rho [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext =>
    ⟨fun _ _ => compiledMove_iff (signatures := []) rho_valid rho_choice rho_aligned (empty_rows _ _)
        (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) rho_typesRedexesOn rho_onObjects
        (suppliesChoices_of_readPlainly rho_readPlainly []) computed inContext (Set.mem_singleton _)
        rho_bindersClosed,
      fun _ _ => compiledReach_iff (signatures := []) rho_valid rho_choice rho_aligned (empty_rows _ _)
        (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) rho_typesRedexesOn rho_onObjects
        (suppliesChoices_of_readPlainly rho_readPlainly []) computed inContext (Set.mem_singleton _)
        rho_bindersClosed⟩⟩

/-- **Totality gives ρ's reachability theorem**: ρ is well-formed and compilable (`TotalityControls.rho_wellFormed`,
`TotalityControls.rho_compilable`), so its clauses are computed, and reachability by its run is reachability in its
sorted GSLT, at the processes (`Totality.wellFormed_reach_iff`). -/
theorem rho_wellFormed_reach : ∃ program, clausesOf rho [] = .ok program ∧
    ∀ {bound : List TypeExpr} {type : TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      type ∈ ({procSort} : Set TypeExpr) → BindersClosed rho type (collectionFreeContexts FreeTypeContext.empty) →
      ∀ {s t : ObjectTerm rho bound type},
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
            (placeRow bound type s.1) (placeRow bound type t.1) ↔
          ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) rho bound type).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) rho bound type).r u t :=
  Totality.wellFormed_reach_iff (signatures := []) TotalityControls.rho_wellFormed TotalityControls.rho_compilable
    rho_choice rho_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
    rho_typesRedexesOn rho_onObjects (suppliesChoices_of_readPlainly rho_readPlainly [])

/-! ## Positive: communication modulo `QuoteDrop` -/

/-- `0`. -/
def zeroProcess : Pattern := .apply "PZero" []

/-- `{@(*@0)?.0, @0!(0)}`: a receive on `@(*@0)` beside a send on `@0`. -/
def droppedExchange : Pattern :=
  .collection .hashBag [.apply "PInput" [quotedDrop, .lambda none zeroProcess],
    .apply "POutput" [nameZero, zeroProcess]] none

/-- `{0}`, the reduct of the communication. -/
def communicated : Pattern := .collection .hashBag [zeroProcess] none

/-- The place of the receive's channel in a parallel composition of a receive and the send `@0!(0)`. -/
def channelPlace : OneHoleContext :=
  .collection .hashBag [] (.apply "PInput" [] .hole [.lambda none zeroProcess])
    [.apply "POutput" [nameZero, zeroProcess]] none

/-- **The receive's channel is a place of sort `Name`**, in the empty context, of every process filling it with a
quoted process. -/
theorem channelPlace_typed {process : Pattern}
    (typed : HasType rho FreeTypeContext.empty [] (channelPlace.fill (.apply "NQuote" [process])) procSort) :
    TypedAt rho FreeTypeContext.empty (.apply "NQuote" [process]) channelPlace [] procSort [] nameSort := by
  have quoted : ∀ rule ∈ rho.terms, rule.label = "NQuote" → TypeExpr.base rule.category = nameSort := by
    decide +kernel
  have receives : ∀ rule ∈ rho.terms, rule.label = "PInput" → TypeExpr.base rule.category = procSort := by
    decide +kernel
  rcases hasType_collection_inversion typed with ⟨_, sameType, -⟩ |
      ⟨parallel, _, element, parallelMember, parallelShape, parallelSort, elements⟩
  · simp [procSort] at sameType
  · have receiveTyped := (Mettapedia.GSLT.LanguageDef.BagNormalForm.elementsHaveType_iff (language := rho)).mp
      elements _ List.mem_cons_self
    obtain ⟨receive, receiveMember, receiveLabel, ordinary, receiveSort, arguments⟩ :=
      hasType_apply_inversion receiveTyped
    obtain rfl : element = procSort := receiveSort.trans (receives receive receiveMember receiveLabel.symm)
    have spine : ArgumentsHaveTypes rho FreeTypeContext.empty [] [.apply "NQuote" [process], .lambda none zeroProcess]
        receive.params := arguments
    generalize parametersIs : receive.params = parameters at spine
    cases spine with
    | cons _ expectedIs channelTyped _ =>
        obtain ⟨quote, quoteMember, quoteLabel, quoteSort⟩ := declared_constructor_of_hasType_apply channelTyped
        obtain rfl := quoteSort.trans (quoted quote quoteMember quoteLabel)
        have inner : TypedAt rho FreeTypeContext.empty (.apply "NQuote" [process])
            (.apply receive.label [] .hole [.lambda none zeroProcess]) [] (.base receive.category) [] nameSort :=
          .application (beforeParams := []) receiveMember ordinary arguments parametersIs rfl expectedIs
            (.here channelTyped)
        rw [← receiveLabel, ← receiveSort] at inner
        have outer := TypedAt.collectionConstructor (before := []) (after := [.apply "POutput" [nameZero, zeroProcess]])
          (rest := none) parallelMember parallelShape elements inner
        rw [← parallelSort] at outer
        exact outer

theorem quotedDrop_object : OpenPatternWellSorted rho FreeTypeContext.empty [] nameSort quotedDrop :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- `QuoteDrop` at the sort `Name`: `@(*@0)` is `@0`. -/
theorem quoteDrop_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) rho [] nameSort quotedDrop nameZero :=
  ⟨0, .oriented (equation := rho.equations.head (by decide +kernel)) (orientation := .forward)
    (scope := BinderScope.empty) (initialBindings := [("N", nameZero)]) (finalBindings := [("N", nameZero)])
    (List.head_mem _) (by decide +kernel) quotedDrop_object (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **`QuoteDrop` at the receive's channel**: `{@(*@0)?.0, @0!(0)}` is `{@0?.0, @0!(0)}`. -/
theorem channel_step :
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) rho [] procSort droppedExchange exchange :=
  .inContext (redex := quotedDrop) (contractum := nameZero) channelPlace
    (channelPlace_typed (checkHasType_sound (by decide +kernel)))
    (representationCompatible_apply "NQuote" "NQuote" _ _) (.inl quoteDrop_instance)

theorem exchange_object : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort exchange :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **The communication**: `{@0?.0, @0!(0)}` steps to `{0}` by `Comm`, sorted at `Proc`. -/
theorem exchange_sortedStep :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort exchange communicated :=
  (rho_typesRedexesAt.step_iff_sortedStep rho_valid rho_choice
    (engineBasePremises_sorted (empty_rows rho _) (empty_builtinRows rho _)) nil_mem_collectionFreeContexts_empty
    exchange_object).mp ⟨1, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

def droppedObject : ObjectTerm rho [] procSort :=
  ⟨droppedExchange, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def exchangeObject : ObjectTerm rho [] procSort := ⟨exchange, exchange_object⟩
def communicatedObject : ObjectTerm rho [] procSort :=
  ⟨communicated, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **Positive: communication on names equal only modulo `QuoteDrop`.** In the sorted GSLT of ρ, `{@(*@0)?.0, @0!(0)}`
rewrites to `{0}`: it is equal to `{@0?.0, @0!(0)}` by `QuoteDrop` at the receive's channel, which communicates. The
compiled run moves from its row to the row of `{@0?.0, @0!(0)}` by an equation move, from there to the row of `{0}` by a
step move, and reaches the row of `{0}`, as `rho_compiledGSLT` states. -/
theorem quoteDrop_communicates : ∃ program, clausesOf rho [] = .ok program ∧
    (objectGSLT (engineBasePremises RelationEnv.empty) rho [] procSort).Step droppedObject communicatedObject ∧
    Moves (premiseRelations RelationEnv.empty rho) program moves (placeRow [] procSort droppedExchange)
      (placeRow [] procSort exchange) ∧
    Moves (premiseRelations RelationEnv.empty rho) program moves (placeRow [] procSort exchange)
      (placeRow [] procSort communicated) ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
      (placeRow [] procSort droppedExchange) (placeRow [] procSort communicated) := by
  obtain ⟨program, computed, compiled⟩ := rho_compiledGSLT
  obtain ⟨move, reach⟩ := compiled nil_mem_collectionFreeContexts_empty
  have rewritten : (objectGSLT (engineBasePremises RelationEnv.empty) rho [] procSort).Step droppedObject
      communicatedObject :=
    ⟨exchangeObject, communicatedObject, Relation.EqvGen.rel _ _ channel_step, exchange_sortedStep,
      Relation.EqvGen.refl _⟩
  exact ⟨program, computed, rewritten,
    (move droppedObject _).mpr ⟨exchangeObject, rfl, .inr (.inl channel_step)⟩,
    (move exchangeObject _).mpr ⟨communicatedObject, rfl, .inl exchange_sortedStep⟩,
    (reach droppedObject communicatedObject).mpr ⟨communicatedObject, .single rewritten, Relation.EqvGen.refl _⟩⟩

/-! ## Negative: different channels do not communicate -/

/-- `@0?.0`, a receive on `@0`. -/
def receiveZero : Pattern := .apply "PInput" [nameZero, .lambda none zeroProcess]

/-- `@(@0?.0)!(0)`, a send on the name `@(@0?.0)`. -/
def sendApart : Pattern := .apply "POutput" [.apply "NQuote" [receiveZero], zeroProcess]

/-- `{@0?.0, @(@0?.0)!(0)}`: a receive on `@0` beside a send on `@(@0?.0)`, a different name. -/
def apartExchange : Pattern := .collection .hashBag [receiveZero, sendApart] none

/-- **Negative: the receive and the send take no step**: `Comm` does not match, and `ParCong` matches only with `S`
bound to the receive or the send, which no rule matches. -/
theorem apartExchange_rewriteAt (fuel : Nat) :
    rewriteAt (engineBasePremises RelationEnv.empty) rho fuel apartExchange = [] :=
  congruences_rewriteAt (stuck := [receiveZero, sendApart]) (by decide +kernel) (fun value inside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact unmatched_rewriteAt (by decide +kernel)) fuel

/-- **Negative: two different channels do not communicate.** `{@0?.0, @(@0?.0)!(0)}` is a process, and no sorted step
at any sort leaves it: its receive and its send are on different names, and neither takes a step. So every move of the
compiled run of ρ from its row is an equation move, a sorted equation step either way at a place. -/
theorem apartExchange_no_step :
    OpenPatternWellSorted rho FreeTypeContext.empty [] procSort apartExchange ∧
      (∀ type t,
        ¬ SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] type apartExchange t) ∧
      ∃ program, clausesOf rho [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty rho) program moves (placeRow [] procSort apartExchange) w →
          ∃ t : ObjectTerm rho [] procSort, w = placeRow [] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) rho [] procSort apartExchange t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) rho [] procSort t.1 apartExchange) := by
  have object : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort apartExchange :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have noStep : ∀ type t,
      ¬ SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] type apartExchange t :=
    fun _ _ => no_sortedStep_of_rewriteAt apartExchange_rewriteAt
  obtain ⟨program, computed, compiled⟩ := rho_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

/-! ## Negative: an ill-sorted intermediate is excluded -/

/-- **ρ does not type its redexes at the sort of bags of names**: `ParCong` matches the bag `{@0}` there, an object
term of that sort, and has no typing at it. So the per-sort statements exclude that sort. -/
theorem rho_untyped_at_nameBags {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} (closed : [] ∈ contexts)
    (nameBags : TypeExpr.collection .hashBag nameSort ∈ sorts) :
    ¬ TypesRedexesOn [] rho FreeTypeContext.empty contexts sorts := by
  intro typed
  obtain ⟨-, object, ⟨_, matched⟩, untyped⟩ := parCong_matches_names
  obtain ⟨scope, sorted, -⟩ := typed parCong (List.getElem_mem _) closed nameBags object matched
  exact untyped scope sorted.typed


/-- **Negative: an ill-sorted intermediate is excluded.** In ρ with the step `@(*n) ~> n` of names, which compiles,
the raw reference step from the bag of names `{@(*@0)}` to `{@0}` binds the process variable `S` of `ParCong` to a
name. It is no sorted step at any sort, the bag is no process, and the compiled run from the row of any process never
reaches the bag's row at the processes. -/
theorem dropBag_excluded : ∃ program, clausesOf rhoNames [] = .ok program ∧
    ¬ OpenPatternWellSorted rhoNames FreeTypeContext.empty [] procSort dropBag ∧
    Step RelationEnv.empty rhoNames dropBag nameBag ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) rhoNames FreeTypeContext.empty [] type dropBag t) ∧
    ∀ s : ObjectTerm rhoNames [] procSort,
      ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rhoNames) program moves)
        (placeRow [] procSort s.1) (placeRow [] procSort dropBag) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf rhoNames [] = .ok program := ⟨_, rfl⟩
  have notProcess : ¬ OpenPatternWellSorted rhoNames FreeTypeContext.empty [] procSort dropBag := by
    intro typed
    have checked := checkOpenPatternWellSorted_complete typed
    revert checked
    decide +kernel
  refine ⟨program, computed, notProcess, dropBag_raw_step.2.1, dropBag_no_sortedStep, fun s reached => ?_⟩
  obtain ⟨u, same, -⟩ := compiledReach_rows (signatures := []) rhoNames_valid rhoNames_choice rhoNames_aligned
    (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) rhoNames_typesRedexesOn
    (onObjects_of_readPlainly rho_readPlainly) (suppliesChoices_of_readPlainly rho_readPlainly []) computed
    nil_mem_collectionFreeContexts_empty (Set.mem_singleton _) (bindersClosed_collectionFree (by decide_cbv)) reached
  obtain ⟨-, -, sameTerm⟩ := EquationRules.placeRow_inj same
  exact notProcess (by rw [sameTerm]; exact u.2)

/-! ## CCS modulo its structural congruence -/

/-- **The canonical presentation of CCS**: the authored one with its binders' display names erased, the presentation
the compiler reads (`EquationRules.compile`). -/
def ccsCanonical : LanguageDef := module_language_view% (some ccs.eraseBinderMetadata)

theorem ccs_canonical : ccs.eraseBinderMetadata = ccsCanonical := by decide_cbv

/-- **The canonical presentation has the authored grammar and rules**; only its equations' binders lose their display
names. -/
theorem ccsCanonical_authored : ccsCanonical.terms = ccs.terms ∧ ccsCanonical.rewrites = ccs.rewrites := by
  decide +kernel

/-- **The reference steps of CCS are those of its canonical presentation**, which has the same rules. -/
theorem ccs_step_iff {source target : Pattern} :
    Step RelationEnv.empty ccs source target ↔ Step RelationEnv.empty ccsCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ccsCanonical_authored.2.symm ccs_aligned

/-- **The compiler refuses the authored equations of CCS** at its first equation with named binders: an equation's
sides are typed with canonical binders only. -/
theorem ccs_refused : clausesOf ccs [] = .error (.equationUntyped "RestrictionExchange@0") :=
  EquationRules.Controls.eq_error_of_refusalOf (by decide +kernel)

theorem ccsCanonical_valid : ccsCanonical.validate = [] := by decide_cbv

theorem ccsCanonical_choice : CollectionChoiceDeterministic ccsCanonical :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ccsCanonical_aligned : ReferenceProfile ccsCanonical := by
  unfold ReferenceProfile
  decide +kernel

/-- **CCS types its redexes at the processes**: `React` and `ParCong` are bags typed at `Proc`, `Tau` is headed by the
sum and `ResCong` by the restriction. -/
theorem ccsCanonical_typesRedexesOn :
    TypesRedexesOn [] ccsCanonical FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort} :=
  typesRedexesOn_proc ccsCanonical_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The equations of CCS are read plainly**: `RestrictionNil`, `RestrictionExchange`, `ScopeExtrusion` and
`EmptyUnit` are premise-free, with the same names and rests on both sides. -/
theorem ccsCanonical_readPlainly : ∀ e ∈ ccsCanonical.equations, EquationReadPlainly e := by decide_cbv

/-- **The binders of CCS are of no collection type**: a restriction binds a name. -/
theorem ccsCanonical_bindersClosed :
    BindersClosed ccsCanonical procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

/-- **The restriction exchange is read by the capture convention.** In the authored presentation its sides,
`ν x0. ν x1. P` and `ν x1. ν x0. P`, differ only in the display names of their binders; erased, they are one pattern, so
the exchange relates a process only to itself. Reading it as the exchange of the two binders asks for its binding
declaration. -/
theorem ccs_exchange_capture : ∀ e ∈ ccs.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

theorem ccsCanonical_compiles : ∃ program, clausesOf ccsCanonical [] = .ok program := by
  have compiles : (clausesOf ccsCanonical []).isOk = true := by decide +kernel
  cases outcome : clausesOf ccsCanonical [] with
  | ok program => exact ⟨program, rfl⟩
  | error _ => rw [outcome] at compiles; cases compiles

/-- **The compiled run of CCS is its sorted GSLT at the processes**, on its canonical presentation, which the compiler
reads and which has the authored grammar and rules (`ccsCanonical_authored`, `ccs_step_iff`). CCS compiles with its
equations; in every context with no variable of a collection type, a move of the compiled run from the row of a process
is exactly a move of the sorted GSLT, a sorted step or a sorted equation step either way, to the row of a process; and
the run reaches the row of a process `t` from the row of a process `s` exactly when the rewrites of the sorted GSLT
reach from `s` a process equivalent to `t` modulo its equations. The restriction exchange is read by the capture
convention (`ccs_exchange_capture`). -/
theorem ccs_compiledGSLT : ∃ program, clausesOf ccsCanonical [] = .ok program ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm ccsCanonical bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm ccsCanonical bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty ccsCanonical bound procSort s t) ∧
      ∀ s t : ObjectTerm ccsCanonical bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen
              (objectGSLT (engineBasePremises RelationEnv.empty) ccsCanonical bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) ccsCanonical bound procSort).r u t := by
  obtain ⟨program, computed⟩ := ccsCanonical_compiles
  exact ⟨program, computed, fun inContext =>
    ⟨fun _ _ => compiledMove_iff (signatures := []) ccsCanonical_valid ccsCanonical_choice ccsCanonical_aligned
        (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) ccsCanonical_typesRedexesOn
        (onObjects_of_readPlainly ccsCanonical_readPlainly) (suppliesChoices_of_readPlainly ccsCanonical_readPlainly [])
        computed inContext (Set.mem_singleton _) ccsCanonical_bindersClosed,
      fun _ _ => compiledReach_iff (signatures := []) ccsCanonical_valid ccsCanonical_choice ccsCanonical_aligned
        (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) ccsCanonical_typesRedexesOn
        (onObjects_of_readPlainly ccsCanonical_readPlainly) (suppliesChoices_of_readPlainly ccsCanonical_readPlainly [])
        computed inContext (Set.mem_singleton _) ccsCanonical_bindersClosed⟩⟩

/-! ## Positive: scope extrusion enables a reaction -/

/-- `0`. -/
def cNil : Pattern := .apply "CNil" []

/-- The sum of one guard. -/
def cSum (guard : Pattern) : Pattern := .apply "CSum" [.collection .hashBag [guard] none]

/-- A restriction. -/
def cNu (body : Pattern) : Pattern := .apply "CNu" [.lambda none body]

/-- A parallel composition. -/
def cPar (elements : List Pattern) : Pattern := .collection .hashBag elements none

/-- `a.0`, an action on the name `#index`. -/
def cAct (index : Nat) : Pattern := cSum (.apply "CAct" [.bvar index, cNil])

/-- `~a.0`, a coaction on the name `#index`. -/
def cCoAct (index : Nat) : Pattern := cSum (.apply "CCoAct" [.bvar index, cNil])

/-- `{ν x. a.0, ~a.0}` under the binder of `a`: the action is under the restriction of `x`, the coaction outside it. -/
def apartPar : Pattern := cPar [cNu (cAct 1), cCoAct 0]

/-- `ν a. {ν x. a.0, ~a.0}`. -/
def extrudable : Pattern := cNu apartPar

/-- `ν a. ν x. {a.0, ~a.0}`: the coaction under the restriction of `x` too, `a` at `#1` there. -/
def extruded : Pattern := cNu (cNu (cPar [cAct 1, cCoAct 1]))

/-- `ν a. ν x. {0, 0}`, the reduct of the reaction. -/
def reacted : Pattern := cNu (cNu (cPar [cNil, cNil]))

/-- **Scope extrusion at the body of `ν a`**: `{ν x. a.0, ~a.0} = ν x. {a.0, ~a.0}`, the coaction lifted under `x`. -/
theorem extrusion_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) ccsCanonical [nameSort] procSort apartPar
      (cNu (cPar [cAct 1, cCoAct 1])) :=
  ⟨0, .oriented (equation := ccsCanonical.equations[2]'(by decide +kernel)) (orientation := .forward)
    (scope := orientationScope ccsCanonical (ccsCanonical.equations[2]'(by decide +kernel)) .forward procSort)
    (initialBindings := [("rest", cPar [cCoAct 0]), ("P", cAct 1)])
    (finalBindings := [("rest", cPar [cCoAct 0]), ("P", cAct 1)]) (List.getElem_mem _) (by decide +kernel)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **The scope extrusion step**: `ν a. {ν x. a.0, ~a.0}` is `ν a. ν x. {a.0, ~a.0}`. -/
theorem extrusion_step :
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsCanonical [] procSort extrudable extruded :=
  .inContext (redex := apartPar) (contractum := cNu (cPar [cAct 1, cCoAct 1])) (.apply "CNu" [] (.lambda none .hole) [])
    (binderBody_typed (by decide +kernel) (checkHasType_sound (by decide +kernel)))
    (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
      (fun _ _ _ shape => Pattern.noConfusion shape))
    (.inl extrusion_instance)

/-- **The reaction**: `ν a. ν x. {a.0, ~a.0}` steps to `ν a. ν x. {0, 0}` by `React` under both restrictions, sorted
at `Proc`. -/
theorem extruded_sortedStep :
    SortedStep (engineBasePremises RelationEnv.empty) ccsCanonical FreeTypeContext.empty [] procSort extruded reacted :=
  (TypesRedexesAt.step_iff_sortedStep ⟨{procSort}, Set.mem_singleton _, ccsCanonical_typesRedexesOn⟩
    ccsCanonical_valid ccsCanonical_choice
    (engineBasePremises_sorted (empty_rows ccsCanonical _) (empty_builtinRows ccsCanonical _))
    nil_mem_collectionFreeContexts_empty (checkOpenPatternWellSorted_sound (by decide +kernel))).mp
    ⟨3, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **No step leaves `ν a. {ν x. a.0, ~a.0}`**: the action and the coaction are on one name, but the coaction is outside
the restriction of `x`, so `React` matches no bag of it. -/
theorem extrudable_rewriteAt (fuel : Nat) :
    rewriteAt (engineBasePremises RelationEnv.empty) ccsCanonical fuel extrudable = [] := by
  have guards : ∀ value ∈ [cAct 1, cCoAct 0], ∀ fuel,
      rewriteAt (engineBasePremises RelationEnv.empty) ccsCanonical fuel value = [] := by
    intro value inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact unmatched_rewriteAt (by decide +kernel)
  have restricted : ∀ fuel,
      rewriteAt (engineBasePremises RelationEnv.empty) ccsCanonical fuel (cNu (cAct 1)) = [] :=
    congruences_rewriteAt (stuck := [cAct 1]) (by decide +kernel)
      (fun value inside => guards value (by simp at inside; simp [inside]))
  have parallel : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ccsCanonical fuel apartPar = [] :=
    congruences_rewriteAt (stuck := [cNu (cAct 1), cCoAct 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact restricted
      · exact guards _ (by simp))
  exact congruences_rewriteAt (stuck := [apartPar]) (by decide +kernel)
    (fun value inside => by simp only [List.mem_singleton] at inside; subst inside; exact parallel) fuel

def extrudableObject : ObjectTerm ccsCanonical [] procSort :=
  ⟨extrudable, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def extrudedObject : ObjectTerm ccsCanonical [] procSort :=
  ⟨extruded, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def reactedObject : ObjectTerm ccsCanonical [] procSort :=
  ⟨reacted, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **Positive: scope extrusion enables a reaction.** No step leaves `ν a. {ν x. a.0, ~a.0}`; modulo scope extrusion it
is `ν a. ν x. {a.0, ~a.0}`, which reacts to `ν a. ν x. {0, 0}`. The compiled run of CCS moves from the first row to the
second by an equation move and from there to the third by a step move, and reaches the third, as `ccs_compiledGSLT`
states. -/
theorem extrusion_reacts : ∃ program, clausesOf ccsCanonical [] = .ok program ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ccsCanonical FreeTypeContext.empty [] type
      extrudable t) ∧
    (objectGSLT (engineBasePremises RelationEnv.empty) ccsCanonical [] procSort).Step extrudableObject reactedObject ∧
    Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves (placeRow [] procSort extrudable)
      (placeRow [] procSort extruded) ∧
    Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves (placeRow [] procSort extruded)
      (placeRow [] procSort reacted) ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves)
      (placeRow [] procSort extrudable) (placeRow [] procSort reacted) := by
  obtain ⟨program, computed, compiled⟩ := ccs_compiledGSLT
  obtain ⟨move, reach⟩ := compiled nil_mem_collectionFreeContexts_empty
  have rewritten : (objectGSLT (engineBasePremises RelationEnv.empty) ccsCanonical [] procSort).Step extrudableObject
      reactedObject :=
    ⟨extrudedObject, reactedObject, Relation.EqvGen.rel _ _ extrusion_step, extruded_sortedStep,
      Relation.EqvGen.refl _⟩
  exact ⟨program, computed, fun _ _ => no_sortedStep_of_rewriteAt extrudable_rewriteAt, rewritten,
    (move extrudableObject _).mpr ⟨extrudedObject, rfl, .inr (.inl extrusion_step)⟩,
    (move extrudedObject _).mpr ⟨reactedObject, rfl, .inl extruded_sortedStep⟩,
    (reach extrudableObject reactedObject).mpr ⟨reactedObject, .single rewritten, Relation.EqvGen.refl _⟩⟩

/-! ## Negative: different names do not react -/

/-- The context of two names. -/
theorem twoNames : [nameSort, nameSort] ∈ collectionFreeContexts FreeTypeContext.empty :=
  collectionFreeContexts_append (binders := [nameSort, nameSort])
    (fun _ inside => by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at inside; rw [inside]; rfl)
    [] nil_mem_collectionFreeContexts_empty

/-- `{a.0, ~b.0}` over two names `a` and `b`. -/
def apartGuards : Pattern := cPar [cAct 1, cCoAct 0]

/-- **Negative: different names do not react.** `{a.0, ~b.0}` is a process over the names `a` and `b`, and no sorted
step at any sort leaves it: `React` asks one name of the action and the coaction. So every move of the compiled run of
CCS from its row is an equation move. -/
theorem apartGuards_no_step :
    OpenPatternWellSorted ccsCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartGuards ∧
      (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ccsCanonical FreeTypeContext.empty
        [nameSort, nameSort] type apartGuards t) ∧
      ∃ program, clausesOf ccsCanonical [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty ccsCanonical) program moves
            (placeRow [nameSort, nameSort] procSort apartGuards) w →
          ∃ t : ObjectTerm ccsCanonical [nameSort, nameSort] procSort,
            w = placeRow [nameSort, nameSort] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsCanonical [nameSort, nameSort]
                procSort apartGuards t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) ccsCanonical [nameSort, nameSort]
                procSort t.1 apartGuards) := by
  have object : OpenPatternWellSorted ccsCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartGuards :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have stuck : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ccsCanonical fuel apartGuards = [] :=
    congruences_rewriteAt (stuck := [cAct 1, cCoAct 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> exact unmatched_rewriteAt (by decide +kernel))
  have noStep : ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ccsCanonical FreeTypeContext.empty
      [nameSort, nameSort] type apartGuards t := fun _ _ => no_sortedStep_of_rewriteAt stuck
  obtain ⟨program, computed, compiled⟩ := ccs_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled twoNames).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_onObjects
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_bindersClosed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_wellFormed_reach
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.channelPlace_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.quoteDrop_communicates
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.apartExchange_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_untyped_at_nameBags
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.dropBag_excluded
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.step_iff_of_rewrites
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.binderBody_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.extrusion_reacts
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.apartGuards_no_step
