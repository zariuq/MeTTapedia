import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules

/-!
# The compiled step at the processes: ρ, π and CCS with their congruences

A step relation lives at a sort. The bag congruence `ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest}` of ρ, π
and CCS is typed at `Proc`, with `S` a process; its left side, a bag whose element is a variable, also matches bags of
names, at which it has no typing (`TypedCorrespondenceModules.parCong_matches_names`). So these calculi do not type
their redexes at every sort, but they type them at the processes (`SortedRewriting.TypesRedexesAt`): every rule that
matches a process has a match-sorted typing at `Proc` whose step premises step from a process. Each presentation is read
from its authored `.module` source, the sorts of its variables inferred, and typed by the checker's verdicts alone.

* **The instances.** ρ (`Comm` and `ParCong`), π (`Comm`, `ParCong`, and the congruence `ResCong` under a
  restriction's binder) and CCS (`React`, `Tau`, `ParCong`, `ResCong`) type their redexes at `Proc`
  (`rho_typesRedexesAt`, `pi_typesRedexesAt`, `ccs_typesRedexesAt`). From every process in a context with no variable
  of a collection type, the compiled relation of steps derives exactly the reference steps, to processes
  (`rho_compiled`, `pi_compiled`, `ccs_compiled`). The compiler refuses the equations of π and CCS, whose binders
  carry names, so their programs are compiled from their grammars and rules, the presentations of their steps
  (`ruleClauses_of_rewrites`).
* **Positive.** From the process `{{@(0)?.{0}, @(0)!(0)}}` the reference step fires `ParCong` through the communication
  inside, to `{{0}}`; the step is sorted at `Proc`, and the compiled program derives it (`parCong_steps`).
* **Negative: the step relation of ρ at `Proc` does not reach names.** The bag of names `{@(0)}` is no process, and no
  reference step leaves it: `ParCong` matches it with `S` bound to the name `@(0)`, and its premise asks a step of a
  name, which no rule of ρ takes (`nameBag_no_step`). So it has no sorted step at any sort.
* **Negative: an ill-sorted raw step.** Add to ρ the rewrite `@(*(n)) ~> n`, at names (`rhoNames`). Then the raw
  engine, which does not read sorts, steps the bag of names `{@(*(@(0)))}` through `ParCong` to `{@(0)}`, the process
  variable `S` bound to a name (`dropBag_raw_step`). It is no sorted step at any sort (`dropBag_no_sortedStep`): the
  sorted step at a sort binds each variable at its declared sort. The extended calculus still types its redexes at
  `Proc` (`rhoNames_typesRedexesOn`), so on processes its reference step is its sorted step there.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../artifacts/oslf-languages/Pi.module"
#module_file "../../../../artifacts/oslf-languages/CCS.module"

namespace Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt applyRuleUsing premisesUsing
  premiseStepUsing mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (mergeBindings_subsumed_left)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step ReferenceProfile contextualStep_iff_step)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open TypedCorrespondence (derives_step_iff_typed)
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (rho procSort nameSort ruleScope premiseBinders nameBag)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## Typed at the processes, by the checker's verdicts -/

/-- The sort a step premise steps at, read from the declaration of its source variable. -/
def premiseSort? (rule : RewriteRule) : Premise → Option TypeExpr
  | .congruence (.fvar key) _ => FreeTypeContext.ofList (premiseContext rule) key
  | _ => none

/-- A step premise from a variable declared at a sort of `sorts` steps at sorts of `sorts`. -/
theorem stepSortsIn_of_premiseSort {language : LanguageDef} {scope : BinderScope} {sorts : Set TypeExpr}
    {rule : RewriteRule} {premise : Premise} {type : TypeExpr}
    (declared : premiseSort? rule premise = some type) (member : type ∈ sorts) :
    StepSortsIn language scope sorts (premiseContext rule) premise := by
  cases premise with
  | congruence source target =>
      cases source <;> simp only [premiseSort?, reduceCtorEq] at declared
      exact @stepSortsIn_of_fvar language scope sorts _ (.congruence (.fvar _) target) _ _ rfl declared member
  | freshness => simp [premiseSort?] at declared
  | scopedStep => simp [premiseSort?] at declared
  | relationQuery => simp [premiseSort?] at declared
  | forAll => simp [premiseSort?] at declared

/-- **A rule the checker types at a sort is match-sorted there**, at the scope its sides give: its premises typed under
the binders of their source variables, which are of no collection type, its instance variables declared once and bound
by its left side or a premise, its premises reading only what is bound before them, and its right rests matched by its
left side. -/
theorem matchSorted_of_checks {language : LanguageDef} {rule : RewriteRule} {type : TypeExpr}
    (checked : checkRuleTyping language rule (ruleScope language rule type) type = true)
    (premises : ∀ premise ∈ rule.premises,
      checkPremiseTyping language [] (ruleScope language rule type) (premiseContext rule)
          (premiseBinders language rule type premise) type premise = true ∧
        ∀ binder ∈ premiseBinders language rule type premise, isCollectionType binder = false)
    (distinct : ((instanceContext rule).map Prod.fst).Nodup)
    (flows : flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true)
    (bound : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames []))
    (rests : ∀ key ∈ restNames rule.right, key ∈ restNames rule.left) :
    MatchSorted [] language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule
      (ruleScope language rule type) type where
  typed := ruleTyping_of_check checked
  premisesTyped := fun premise inside => ⟨premiseBinders language rule type premise,
    premiseTyping_of_check (premises premise inside).1, collectionFreeContexts_append (premises premise inside).2⟩
  distinct := distinct
  flows := flows
  declaredBound := bound
  rightRestsSplice := fun key inside => .inl (List.mem_append_left _ (rests key inside))

/-- The checker's verdicts on a rule at `Proc`: its typing, its premises typed under binders of no collection type and
stepping from a variable declared a process, its instance variables declared once, its right rests matched by its
left side, and a left side that is constructor-headed or a collection. -/
def ProcChecks (language : LanguageDef) (rule : RewriteRule) : Prop :=
  checkRuleTyping language rule (ruleScope language rule procSort) procSort = true ∧
    (∀ premise ∈ rule.premises,
      checkPremiseTyping language [] (ruleScope language rule procSort) (premiseContext rule)
          (premiseBinders language rule procSort premise) procSort premise = true ∧
        (∀ binder ∈ premiseBinders language rule procSort premise, isCollectionType binder = false) ∧
        premiseSort? rule premise = some procSort) ∧
    ((instanceContext rule).map Prod.fst).Nodup ∧
    (∀ key ∈ restNames rule.right, key ∈ restNames rule.left) ∧
    (constructorHeaded rule.left || isCollectionPattern rule.left) = true

instance (language : LanguageDef) (rule : RewriteRule) : Decidable (ProcChecks language rule) := by
  unfold ProcChecks
  infer_instance

/-- **A rule the checker types at `Proc` types its redexes at the processes**, when its premises read only what is
bound before them and its instance variables are bound by its left side or a premise. -/
theorem ruleTypesRedexesOn_proc {language : LanguageDef} (valid : language.validate = []) {rule : RewriteRule}
    (checked : ProcChecks language rule)
    (flows : flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true)
    (bound : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames [])) :
    RuleTypesRedexesOn [] language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort}
      rule := by
  obtain ⟨typed, premises, distinct, rests, shaped⟩ := checked
  exact ruleTypesRedexesOn_base valid
    (matchSorted_of_checks typed (fun premise inside => ⟨(premises premise inside).1, (premises premise inside).2.1⟩)
      distinct flows bound rests)
    (fun premise inside => stepSortsIn_of_premiseSort (premises premise inside).2.2 (Set.mem_singleton _)) shaped

/-- **A calculus types its redexes at the processes** when the checker types each of its rules at `Proc`, each step
premise steps from a variable declared a process, and each left side is constructor-headed or a collection. -/
theorem typesRedexesOn_proc {language : LanguageDef} (valid : language.validate = [])
    (checked : ∀ rule ∈ language.rewrites, ProcChecks language rule)
    (flows : ∀ rule ∈ language.rewrites,
      flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true)
    (bound : ∀ rule ∈ language.rewrites, ∀ entry ∈ instanceContext rule,
      entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames [])) :
    TypesRedexesOn [] language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort} :=
  fun rule member => ruleTypesRedexesOn_proc valid (checked rule member) (flows rule member) (bound rule member)

/-- A calculus that types its redexes at the processes types them at `Proc`. -/
theorem typesRedexesAt_proc {language : LanguageDef} (valid : language.validate = [])
    (checked : ∀ rule ∈ language.rewrites, ProcChecks language rule)
    (flows : ∀ rule ∈ language.rewrites,
      flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true)
    (bound : ∀ rule ∈ language.rewrites, ∀ entry ∈ instanceContext rule,
      entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames [])) :
    TypesRedexesAt [] language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  ⟨{procSort}, Set.mem_singleton _, typesRedexesOn_proc valid checked flows bound⟩

/-- The clauses of a presentation's rules are the clauses of the rules of any presentation with the same rules. -/
theorem ruleClauses_of_rewrites {first second : LanguageDef} {program : List DemandTransformation.Clause}
    (clauses : DemandRules.RuleClauses first program) (same : first.rewrites = second.rewrites) :
    DemandRules.RuleClauses second program where
  collections := clauses.collections
  build := clauses.build
  byCapture := by rw [← same]; exact clauses.byCapture
  shape := by rw [← same]; exact clauses.shape
  clause := by rw [← same]; exact clauses.clause
  onlyRules := by rw [← same]; exact clauses.onlyRules
  forAlls := clauses.forAlls
  quantified := by rw [← same]; exact clauses.quantified

/-- **The compiled step of a calculus typed at the processes** is the reference step, to processes, from every
process in a context with no variable of a collection type, for a program holding the clauses of its rules. -/
theorem compiled_at_proc {language : LanguageDef} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (aligned : ReferenceProfile language)
    (presentation : TypesRedexesAt [] language FreeTypeContext.empty
      (collectionFreeContexts FreeTypeContext.empty) procSort)
    {program : List DemandTransformation.Clause} (clauses : DemandRules.RuleClauses language program)
    {bound : List TypeExpr} {s : Pattern} (inContext : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound procSort s) (w : Expr) :
    Derives (premiseRelations RelationEnv.empty language) program stepRelation (encode s) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty language s t ∧
        OpenPatternWellSorted language FreeTypeContext.empty bound procSort t :=
  derives_step_iff_typed (signatures := []) valid choice aligned (empty_rows _ _) (empty_builtinRows _ _)
    (EquationRules.Controls.empty_dataRows _) presentation clauses inContext sourceObject

/-! ## ρ: communication and the bag congruence -/

theorem rho_valid : rho.validate = [] := by decide_cbv

theorem rho_choice : CollectionChoiceDeterministic rho :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem rho_aligned : ReferenceProfile rho := by
  unfold ReferenceProfile
  decide +kernel

/-- **ρ types its redexes at the processes**: `Comm` and `ParCong`, both bags, are typed at `Proc`, and `ParCong`'s
premise steps from the process `S`. -/
theorem rho_typesRedexesOn :
    TypesRedexesOn [] rho FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort} :=
  typesRedexesOn_proc rho_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

theorem rho_typesRedexesAt :
    TypesRedexesAt [] rho FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  ⟨{procSort}, Set.mem_singleton _, rho_typesRedexesOn⟩

/-- **The compiled step of the ρ-calculus on processes** is the reference step, to processes, in every context with
no variable of a collection type. -/
theorem rho_compiled : ∃ program, clausesOf rho [] = .ok program ∧
    ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted rho FreeTypeContext.empty bound procSort s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty rho) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty rho s t ∧
            OpenPatternWellSorted rho FreeTypeContext.empty bound procSort t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf rho [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    compiled_at_proc rho_valid rho_choice rho_aligned rho_typesRedexesAt (clausesOf_spec computed).1 inContext
      sourceObject w⟩

/-! ## π: communication, the bag congruence and the congruence under restriction -/

def pi : LanguageDef := module_language_view% PiCalc.language.toOption

theorem pi_loaded : PiCalc.language.toOption = some pi := by decide +kernel

theorem pi_valid : pi.validate = [] := by decide_cbv

theorem pi_choice : CollectionChoiceDeterministic pi :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem pi_aligned : ReferenceProfile pi := by
  unfold ReferenceProfile
  decide +kernel

/-- **π types its redexes at the processes**: `Comm` and `ParCong` are bags typed at `Proc`, and `ResCong` is headed
by the restriction, its premise typed under the restriction's binder. -/
theorem pi_typesRedexesAt :
    TypesRedexesAt [] pi FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  typesRedexesAt_proc pi_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The compiled step of the π-calculus on processes** is the reference step, to processes, in every context with
no variable of a collection type. The compiler refuses π's equations, whose binders carry names, so the program is
compiled from π's grammar and rules, the presentation of its step. -/
theorem pi_compiled : ∃ program, clausesOf { pi with «equations» := [] } [] = .ok program ∧
    ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted pi FreeTypeContext.empty bound procSort s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty pi) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty pi s t ∧
            OpenPatternWellSorted pi FreeTypeContext.empty bound procSort t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf { pi with «equations» := [] } [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    compiled_at_proc pi_valid pi_choice pi_aligned pi_typesRedexesAt
      (ruleClauses_of_rewrites (clausesOf_spec computed).1 rfl) inContext sourceObject w⟩

/-! ## CCS: reaction, internal action and the congruences -/

def ccs : LanguageDef := module_language_view% CCS.language.toOption

theorem ccs_loaded : CCS.language.toOption = some ccs := by decide +kernel

theorem ccs_valid : ccs.validate = [] := by decide_cbv

theorem ccs_choice : CollectionChoiceDeterministic ccs :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ccs_aligned : ReferenceProfile ccs := by
  unfold ReferenceProfile
  decide +kernel

/-- **CCS types its redexes at the processes**: `React` and `ParCong` are bags typed at `Proc`, `Tau` is headed by the
sum and `ResCong` by the restriction. -/
theorem ccs_typesRedexesAt :
    TypesRedexesAt [] ccs FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  typesRedexesAt_proc ccs_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The compiled step of CCS on processes** is the reference step, to processes, in every context with no variable
of a collection type. The compiler refuses CCS's equations, whose binders carry names, so the program is compiled from
CCS's grammar and rules, the presentation of its step. -/
theorem ccs_compiled : ∃ program, clausesOf { ccs with «equations» := [] } [] = .ok program ∧
    ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted ccs FreeTypeContext.empty bound procSort s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty ccs) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty ccs s t ∧
            OpenPatternWellSorted ccs FreeTypeContext.empty bound procSort t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf { ccs with «equations» := [] } [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    compiled_at_proc ccs_valid ccs_choice ccs_aligned ccs_typesRedexesAt
      (ruleClauses_of_rewrites (clausesOf_spec computed).1 rfl) inContext sourceObject w⟩

/-! ## Controls: the bag congruence at the processes -/

/-- The name `@(0)`. -/
def nameZero : Pattern := .apply "NQuote" [.apply "PZero" []]

/-- The process `{@(0)?.{0}, @(0)!(0)}`, an input and an output on `@(0)`. -/
def exchange : Pattern :=
  .collection .hashBag [.apply "PInput" [nameZero, .lambda none (.apply "PZero" [])],
    .apply "POutput" [nameZero, .apply "PZero" []]] none

/-- The process `{{@(0)?.{0}, @(0)!(0)}}`, the exchange inside a bag. -/
def nestedExchange : Pattern := .collection .hashBag [exchange] none

/-- The process `{{0}}`. -/
def nestedResult : Pattern := .collection .hashBag [.collection .hashBag [.apply "PZero" []] none] none

/-- **Positive: `ParCong` from a bag of processes.** `{{@(0)?.{0}, @(0)!(0)}}` is a process, and `ParCong` is the
one rule matching it; its reference step goes through the communication inside, to `{{0}}`; the step is sorted at
`Proc`; and the compiled program derives it. -/
theorem parCong_steps :
    OpenPatternWellSorted rho FreeTypeContext.empty [] procSort nestedExchange ∧
      (∀ rule ∈ rho.rewrites, matchPattern rule.left nestedExchange ≠ [] → rule.name = "ParCong") ∧
      Step RelationEnv.empty rho nestedExchange nestedResult ∧
      SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort nestedExchange
        nestedResult ∧
      ∃ program, clausesOf rho [] = .ok program ∧
        Derives (premiseRelations RelationEnv.empty rho) program stepRelation (encode nestedExchange)
          (encode nestedResult) := by
  have object : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort nestedExchange :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have contextual : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) rho
      nestedExchange nestedResult :=
    ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stepped := (contextualStep_iff_step RelationEnv.empty rho rho_aligned).mp contextual
  obtain ⟨program, computed, compiled⟩ := rho_compiled
  refine ⟨object, by decide +kernel, stepped,
    (rho_typesRedexesAt.step_iff_sortedStep rho_valid rho_choice
      (engineBasePremises_sorted (empty_rows rho _) (empty_builtinRows rho _))
      nil_mem_collectionFreeContexts_empty object).mp contextual,
    program, computed, (compiled nil_mem_collectionFreeContexts_empty object _).mpr ⟨_, rfl, stepped, ?_⟩⟩
  exact checkOpenPatternWellSorted_sound (by decide +kernel)

/-- No rule of ρ matches the name `@(0)`, so it takes no step at any depth. -/
theorem nameZero_rewriteAt (fuel : Nat) :
    rewriteAt (engineBasePremises RelationEnv.empty) rho fuel nameZero = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      have unmatched : ∀ rule ∈ rho.rewrites, matchPattern rule.left nameZero = [] := by decide +kernel
      simp only [rewriteAt]
      exact List.flatMap_eq_nil_iff.mpr fun rule member => by simp [applyRuleUsing, unmatched rule member]

/-- The rule of ρ that matches the bag of names `{@(0)}` is `ParCong`, with `S` bound to the name `@(0)`, whose
premise asks a step of it; so the bag takes no step at any depth. -/
theorem nameBag_rewriteAt (fuel : Nat) :
    rewriteAt (engineBasePremises RelationEnv.empty) rho fuel nameBag = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      have matched : ∀ rule ∈ rho.rewrites, ∀ bindings ∈ matchPatternForRule rho rule nameBag,
          rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧ applyBindings bindings (.fvar "S") = nameZero := by
        decide +kernel
      simp only [rewriteAt]
      refine List.flatMap_eq_nil_iff.mpr fun rule member => ?_
      unfold applyRuleUsing
      refine List.flatMap_eq_nil_iff.mpr fun bindings found => ?_
      obtain ⟨premises, source⟩ := matched rule member bindings found
      simp [premises, premisesUsing, premiseStepUsing, source, nameZero_rewriteAt fuel]

/-- **Negative: the step relation of ρ at `Proc` does not reach names.** The bag of names `{@(0)}` is an object term
of bags of names and no process, and no reference step leaves it: `ParCong` matches it with `S` bound to the name
`@(0)`, and its premise asks a step of a name, which no rule of ρ takes. So no sorted step at any sort leaves it. -/
theorem nameBag_no_step :
    OpenPatternWellSorted rho FreeTypeContext.empty [] (.collection .hashBag nameSort) nameBag ∧
      ¬ OpenPatternWellSorted rho FreeTypeContext.empty [] procSort nameBag ∧
      (∀ t, ¬ Step RelationEnv.empty rho nameBag t) ∧
      ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] type nameBag t := by
  have noStep : ∀ t,
      ¬ Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) rho nameBag t :=
    fun t ⟨fuel, step⟩ => by
      have member := mem_rewriteAt_iff_stepAt.mpr step
      rw [nameBag_rewriteAt] at member
      cases member
  refine ⟨checkOpenPatternWellSorted_sound (by decide +kernel), fun typed => ?_,
    fun t stepped => noStep t ((contextualStep_iff_step RelationEnv.empty rho rho_aligned).mpr stepped),
    fun _ t sorted => noStep t (step_of_sortedStep sorted)⟩
  have checked := checkOpenPatternWellSorted_complete typed
  revert checked
  decide +kernel

/-! ## Controls: an ill-sorted raw step -/

/-- The rewrite `@(*(n)) ~> n`, at names: the equation `QuoteDrop` read left to right. -/
def unquote : RewriteRule where
  «name» := "Unquote"
  typeContext := [("N", nameSort)]
  premises := []
  left := .apply "NQuote" [.apply "PDrop" [.fvar "N"]]
  right := .fvar "N"

/-- ρ with a step of names, `unquote`. -/
def rhoNames : LanguageDef := { rho with «rewrites» := rho.rewrites ++ [unquote] }

theorem rhoNames_valid : rhoNames.validate = [] := by decide_cbv

theorem rhoNames_choice : CollectionChoiceDeterministic rhoNames :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem rhoNames_aligned : ReferenceProfile rhoNames := by
  unfold ReferenceProfile
  decide +kernel

/-- The name `@(*(@(0)))`. -/
def quotedDrop : Pattern := .apply "NQuote" [.apply "PDrop" [nameZero]]

/-- The bag of names `{@(*(@(0)))}`. -/
def dropBag : Pattern := .collection .hashBag [quotedDrop] none

/-- **The extended calculus types its redexes at the processes**: ρ's rules are typed at `Proc` as before, and
`unquote`, headed by a name constructor, at `Name`. On processes its reference step is its sorted step at `Proc`
(`SortedRewriting.TypesRedexesAt.step_iff_sortedStep`). -/
theorem rhoNames_typesRedexesOn :
    TypesRedexesOn [] rhoNames FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort} := by
  have checked : ∀ rule ∈ rho.rewrites, ProcChecks rhoNames rule := by decide +kernel
  have flows : ∀ rule ∈ rho.rewrites,
      flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true := by decide_cbv
  have bound : ∀ rule ∈ rho.rewrites, ∀ entry ∈ instanceContext rule,
      entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames []) := by decide_cbv
  intro rule member
  rcases List.mem_append.mp member with authored | added
  · exact ruleTypesRedexesOn_proc rhoNames_valid (checked rule authored) (flows rule authored)
      (bound rule authored)
  · rw [List.mem_singleton] at added
    subst added
    exact ruleTypesRedexesOn_of_headed rhoNames_valid
      (matchSorted_of_checks (type := nameSort) (by decide +kernel) (fun _ inside => by cases inside)
        (by decide +kernel) rfl (by decide_cbv) (fun _ inside => by cases inside))
      (fun _ inside => by cases inside) ⟨_, _, rfl⟩

/-- **The raw engine takes an ill-sorted step.** It does not read sorts: `{@(*(@(0)))}` is an object term of bags of
names, and its reference step fires `ParCong` with the process variable `S` bound to the name `@(*(@(0)))`, whose
premise `unquote` steps, to the bag of names `{@(0)}`. -/
theorem dropBag_raw_step :
    OpenPatternWellSorted rhoNames FreeTypeContext.empty [] (.collection .hashBag nameSort) dropBag ∧
      Step RelationEnv.empty rhoNames dropBag nameBag ∧
      ∀ rule ∈ rhoNames.rewrites, ∀ bindings ∈ matchPatternForRule rhoNames rule dropBag,
        rule.premises = [.congruence (.fvar "S") (.fvar "T")] ∧ ("S", procSort) ∈ instanceContext rule ∧
          bindings.find? (·.1 == "S") = some ("S", quotedDrop) :=
  ⟨checkOpenPatternWellSorted_sound (by decide +kernel),
    (contextualStep_iff_step RelationEnv.empty rhoNames rhoNames_aligned).mp
      ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩,
    by decide +kernel⟩

/-- **Negative: the sorted step excludes the ill-sorted raw step.** No sorted step at any sort leaves `{@(*(@(0)))}`:
the one rule that matches it, `ParCong`, binds the process variable `S` to a name, and a sorted step binds each
variable at its declared sort. -/
theorem dropBag_no_sortedStep (type : TypeExpr) (t : Pattern) :
    ¬ SortedStep (engineBasePremises RelationEnv.empty) rhoNames FreeTypeContext.empty [] type dropBag t := by
  have quoted : ∀ constructor ∈ rhoNames.terms, constructor.label = "NQuote" →
      TypeExpr.base constructor.category = nameSort := by
    decide +kernel
  rintro ⟨fuel, step⟩
  cases step with
  | @rule _ _ _ _ _ rule scope initial final member matched premises _ sorted _ _ =>
      obtain ⟨premiseShape, declared, found⟩ := dropBag_raw_step.2.2 rule member initial matched
      rw [premiseShape] at premises
      cases premises with
      | cons first rest =>
          cases rest
          cases first with
          | congruence _ _ merged =>
              have carrier := sorted "S" procSort declared
              rw [applyBindings, mergeBindings_subsumed_left merged found] at carrier
              obtain ⟨constructor, constructorMember, labelled, sort⟩ :=
                declared_constructor_of_hasType_apply carrier.1
              rw [quoted constructor constructorMember labelled] at sort
              exact absurd sort (by decide)

end Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.rho_typesRedexesAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.rho_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.pi_typesRedexesAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.pi_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.ccs_typesRedexesAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.ccs_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.parCong_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.nameBag_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.rhoNames_typesRedexesOn
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.dropBag_raw_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi.dropBag_no_sortedStep
