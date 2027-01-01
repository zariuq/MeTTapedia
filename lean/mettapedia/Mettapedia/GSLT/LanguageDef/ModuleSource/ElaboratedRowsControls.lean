module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

/-!
# Controls: explicit substitutions and the kinds of literals

Each control reads an authored `.module` file twice: as elaborated, and with its rules as elaboration wrote them
before their applications were substitutions and their literals were read at the kinds of their positions (the rules
as written, `BareCollectionSpelling.writtenLanguage`, in the representation of the terms). The languages are computed
views of the elaborations: `CollectionNamedSets`'s is proved equal to its elaboration (`namedSets_loaded`), and
Rholang's and OrientedRho's, whose proof-producing elaboration does not finish within a control's budget, are checked
equal to theirs by evaluation (`#guard`).

* **A communication that produced no term now substitutes.** Rholang's `RComm` writes the continuation as
  `(subst ^x.p (NQuote q))`. As elaboration wrote it, the application stays a node `$eval`, so the rule fires on its
  redex `{(PInput @0 ^.*#0), (POutput @0 0)}` and produces `{$eval(^.*#0, @0)}`, which is no term of the language
  (`rholangBefore_reduct`, `rholangBefore_reduct_not_object`). Elaborated, the rule substitutes
  (`rholang_substitutes_written`): it is typed at `Proc` (`rcomm_typed`), and fires on the redex to the object term
  `{*(@0)}` (`rholang_reduct`, `rholang_reduct_object`), which the compiled program derives as the reference step does
  (`rholang_compiled`).
* **A dead rule now fires.** `CollectionNamedSets` writes `Observe : (Reach {(A), (B)}) ~> (Seen {(A), (B)})` at the
  parameters `nodes:HashSet(Node)`. As written the literal is a bag, so the rule matches no object term
  (`namedSetsBefore_observe_dead`) and its compiled program derives no step from `(Reach #{A, B})`
  (`namedSetsBefore_not_compiled`). Elaborated, the literals are sets (`namedSets_rekinds_written`), the rule is typed
  at `Graph` (`observe_typed`), and the compiled program derives exactly the reference steps from `(Reach #{A, B})`,
  among them the step to `(Seen #{A, B})` (`namedSets_compiled`). Nothing is lost: the rules as written are kind
  separated (`namedSetsBefore_separated`), so every reference step of them from an object term is one of the
  elaboration (`namedSetsBefore_steps_kept`).
* **A substitution chain.** `OrientedRho`'s `RComm` writes `(subst (subst ^X.^d.P Q) D)` twice; elaborated, each is
  `[Q/#0]([D/#0]P)`, the rule is typed at `Proc` (`orientedComm_typed`), and it fires on its redex to the object term
  that acts on the substituted continuation twice (`oriented_reduct`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRowsControls

#module_file "../../../../artifacts/upstream-authoring-20261008/UnivAlg.module"
#module_file "../../../../artifacts/upstream-authoring-20261008/Rholang.module"
#module_file "../../../../../../metta/gslt/module/CollectionNamedSets.module"
#module_file "../../../../../../metta/gslt/module/OrientedRho.module"

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (matchPattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (unwrapLanguage explicitSubstLanguage)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (reducts)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted checkOpenPatternWellSorted_sound
  checkOpenPatternWellSorted_complete)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (writtenLanguage)
open Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
open Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

theorem exists_of_isOk {ε α : Type} {r : Except ε α} (ok : r.isOk = true) : ∃ value, r = .ok value := by
  cases r with
  | ok value => exact ⟨value, rfl⟩
  | error _ => cases ok

/-- The elaborated grammar and equations with the rules as written, in the representation of the terms, with their
inferred sorts. -/
def beforeRows (elaborated written : LanguageDef.Source) : LanguageDef.Source :=
  unwrapLanguage { elaborated with
    «rewrites» := written.rewrites.zipWith (fun writtenRule elaboratedRule =>
      { writtenRule with typeContext := elaboratedRule.typeContext }) elaborated.rewrites }

/-! ## Rholang: a communication that produced no term now substitutes -/

def rholang : LanguageDef.Source := module_language_view% Rholang.language.toOption

#guard Rholang.language.toOption == some rholang

def rholangWritten : LanguageDef.Source := module_language_view% (writtenLanguage Rholang.library Rholang.module)

#guard writtenLanguage Rholang.library Rholang.module == some rholangWritten

/-- Rholang's rules as elaboration wrote them before their applications were substitutions. -/
def rholangBefore : LanguageDef.Source := beforeRows rholang rholangWritten

/-- **The elaborated rules are the rules as written, with explicit substitutions.** -/
theorem rholang_substitutes_written : rekindLanguage (explicitSubstLanguage rholangBefore) = rholang := by
  decide_cbv

/-- `RComm` as written: its continuation is the application `$eval(^x.p, @q)`. -/
theorem rholangBefore_rcomm_right :
    (rholangBefore.rewrites[3]?.map fun rule => (rule.name, rule.right)) = some ("RComm", .collection .hashBag
      [Pattern.eval (.lambda (some "x") (.fvar "p")) (.apply "NQuote" [.fvar "q"])] (some "rest")) := by
  decide_cbv

/-- `RComm` elaborated: its continuation is the substitution `[@q/#0]p`. -/
theorem rholang_rcomm_right :
    (rholang.rewrites[3]?.map fun rule => (rule.name, rule.right)) = some ("RComm", .collection .hashBag
      [.subst (.fvar "p") (.apply "NQuote" [.fvar "q"])] (some "rest")) := by
  decide_cbv

/-- The canonical presentation, binder metadata erased, as object terms carry it. -/
def rholangCanonical : LanguageDef.Source := module_language_view% (some rholang.eraseBinderMetadata)

theorem rholang_canonical : rholang.eraseBinderMetadata = rholangCanonical := by decide_cbv

def rholangBeforeCanonical : LanguageDef.Source := rholangBefore.eraseBinderMetadata

def zero : Pattern := .apply "PZero" []

/-- `{(PInput @0 ^.*#0), (POutput @0 0)}`: receive on `@0`, and continue by dropping the received name. -/
def rholangRedex : Pattern :=
  .collection .hashBag [.apply "PInput" [.apply "NQuote" [zero], .lambda none (.apply "PDrop" [.bvar 0])],
    .apply "POutput" [.apply "NQuote" [zero], zero]] none

/-- `{*(@0)}`. -/
def rholangReduct : Pattern := .collection .hashBag [.apply "PDrop" [.apply "NQuote" [zero]]] none

/-- `{$eval(^.*#0, @0)}`. -/
def rholangBeforeReduct : Pattern :=
  .collection .hashBag [Pattern.eval (.lambda none (.apply "PDrop" [.bvar 0])) (.apply "NQuote" [zero])] none

theorem rholangRedex_object :
    OpenPatternWellSorted rholangCanonical FreeTypeContext.empty [] (.base "Proc") rholangRedex :=
  checkOpenPatternWellSorted_sound (by decide_cbv)

/-- **Negative, before.** As written, the rules take the redex to `{$eval(^.*#0, @0)}` only. -/
theorem rholangBefore_reduct : reducts rholangBeforeCanonical 3 rholangRedex = [rholangBeforeReduct] := by
  decide_cbv

/-- **Negative, before.** That reduct is no term of the language: no constructor is the application `$eval`. -/
theorem rholangBefore_reduct_not_object :
    ¬ OpenPatternWellSorted rholangCanonical FreeTypeContext.empty [] (.base "Proc") rholangBeforeReduct := by
  intro object
  have checked := checkOpenPatternWellSorted_complete object
  revert checked
  decide_cbv

/-- **Positive, after.** Elaborated, the rules take the redex to `{*(@0)}` only. -/
theorem rholang_reduct : reducts rholangCanonical 3 rholangRedex = [rholangReduct] := by decide_cbv

/-- **Positive, after.** That reduct is an object term. -/
theorem rholang_reduct_object :
    OpenPatternWellSorted rholangCanonical FreeTypeContext.empty [] (.base "Proc") rholangReduct :=
  checkOpenPatternWellSorted_sound (by decide_cbv)

/-- `RComm`, elaborated, in the canonical presentation. -/
def rcomm : RewriteRule := rholangCanonical.rewrites[3]'(by decide_cbv)

theorem rcomm_name : rcomm.name = "RComm" := by decide_cbv

/-- The scope of `RComm`'s variables: the continuation `p` is captured under the received name. -/
def rcommScope : BinderScope := fun key => if key = "p" then [.base "Name"] else []

/-- **Positive, after.** `RComm` is typed at `Proc`. -/
theorem rcomm_typed : SortedRewriting.RuleTyping rholangCanonical rcomm rcommScope (.base "Proc") :=
  SortedRewriting.ruleTyping_of_check (by decide_cbv)

/-- **The reference agrees.** The compiled program of the elaborated Rholang derives exactly the reference steps
from the redex, and among them the step `RComm` takes to `{*(@0)}`. -/
theorem rholang_compiled : ∃ program, clausesOf rholangCanonical [] = .ok program ∧
    (∀ w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr,
      Derives (premiseRelations RelationEnv.empty rholangCanonical) program stepRelation (encode rholangRedex) w ↔
        ∃ t, w = encode t ∧ Step RelationEnv.empty rholangCanonical rholangRedex t) ∧
    Derives (premiseRelations RelationEnv.empty rholangCanonical) program stepRelation (encode rholangRedex)
      (encode rholangReduct) := by
  obtain ⟨program, computed⟩ := exists_of_isOk (r := clausesOf rholangCanonical []) (by decide_cbv)
  have correspondence := fun w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr =>
    DemandRules.derives_step_iff (s := rholangRedex) (w := w) (EquationRules.Controls.empty_dataRows _)
    (EquationRules.LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide +kernel) _) (by decide +kernel)
  have publicStep := fun w => (correspondence w).trans (exists_congr fun t =>
    and_congr Iff.rfl (Mettapedia.OSLF.MeTTaIL.ReferenceStep.fixed_iff_step_of_transfers
      (L := rholangCanonical) (s := rholangRedex) (by decide +kernel) (by decide +kernel) RelationEnv.empty t))
  refine ⟨program, computed, publicStep, (publicStep _).mpr ⟨_, rfl,
    .rule 3 [("q", zero), ("rest", .collection .hashBag [] none), ("p", .apply "PDrop" [.bvar 0]),
      ("n", .apply "NQuote" [zero])] [], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff RelationEnv.empty rholangCanonical _).mp
    (by decide +kernel)

/-! ## CollectionNamedSets: a dead rule now fires -/

def namedSets : LanguageDef.Source := module_language_view% CollectionNamedSets.language.toOption

theorem namedSets_loaded : CollectionNamedSets.language.toOption = some namedSets := by decide_cbv

def namedSetsWritten : LanguageDef.Source :=
  module_language_view% (writtenLanguage CollectionNamedSets.library CollectionNamedSets.module)

theorem namedSetsWritten_loaded :
    writtenLanguage CollectionNamedSets.library CollectionNamedSets.module = some namedSetsWritten := by
  decide_cbv

/-- The rules as elaboration wrote them before their literals were read at the kinds of their positions. -/
def namedSetsBefore : LanguageDef.Source := beforeRows namedSets namedSetsWritten

/-- **The elaborated rules are the rules as written, with their literals at the kinds of their positions.** -/
theorem namedSets_rekinds_written : rekindLanguage (explicitSubstLanguage namedSetsBefore) = namedSets := by
  decide_cbv

theorem namedSets_valid : namedSets.validate = [] := by decide_cbv

theorem namedSets_choice : WellSorted.CollectionChoiceDeterministic namedSets :=
  WellSorted.collectionChoiceDeterministic_of_check (by decide_cbv)

/-- `Observe` as written. -/
def observeBefore : RewriteRule := namedSetsBefore.rewrites.head (by decide_cbv)

theorem observeBefore_left : observeBefore.left =
    .apply "Reach" [.collection .hashBag [.apply "A" [], .apply "B" []] none] := by
  decide_cbv

/-- **Negative, before.** `Observe` as written matches no object term: its literal is a bag where `Reach` takes a
set. -/
theorem namedSetsBefore_observe_dead {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
    {term : Pattern} (object : OpenPatternWellSorted namedSets free bound type term) :
    matchPattern observeBefore.left term = [] :=
  matchPattern_eq_nil_of_kindMismatch namedSets_valid namedSets_choice (by decide_cbv) object.1

/-- `(Reach #{A, B})`. -/
def reach : Pattern := .apply "Reach" [.collection .hashSet [.apply "A" [], .apply "B" []] none]

/-- `(Seen #{A, B})`. -/
def seen : Pattern := .apply "Seen" [.collection .hashSet [.apply "A" [], .apply "B" []] none]

theorem reach_object : OpenPatternWellSorted namedSets FreeTypeContext.empty [] (.base "Graph") reach :=
  checkOpenPatternWellSorted_sound (by decide_cbv)

theorem namedSetsBefore_valid : namedSetsBefore.validate = [] := by decide_cbv

/-- **Negative, before, compiled.** The compiled program of the rules as written derives no step from
`(Reach #{A, B})`: every compiled step is a reference step, and no rule as written matches it. -/
theorem namedSetsBefore_not_compiled : ∃ program, clausesOf namedSetsBefore [] = .ok program ∧
    ∀ w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr,
      ¬ Derives (premiseRelations RelationEnv.empty namedSetsBefore) program stepRelation (encode reach) w := by
  obtain ⟨program, computed⟩ := exists_of_isOk (r := clausesOf namedSetsBefore []) (by decide_cbv)
  refine ⟨program, computed, fun w derived => ?_⟩
  obtain ⟨t, -, step⟩ := (DemandRules.derives_step_iff (EquationRules.Controls.empty_dataRows _)
    (EquationRules.LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide +kernel) _) (by decide +kernel)).mp derived
  obtain ⟨rule, member, initial, -, -, matched, -⟩ :=
    (StepPremises.step_iff (by decide_cbv :
      ∀ rule ∈ namedSetsBefore.rewrites, StepPremises.captureCompatible rule = true)).mp step
  have every : ∀ rule ∈ namedSetsBefore.rewrites, kindMismatch namedSetsBefore none rule.left = true := by
    decide_cbv
  have none := matchPattern_eq_nil_of_kindMismatch namedSetsBefore_valid
    (WellSorted.collectionChoiceDeterministic_of_check (by decide_cbv)) (every rule member)
    (checkOpenPatternWellSorted_sound (language := namedSetsBefore) (free := FreeTypeContext.empty) (bound := [])
      (expected := .base "Graph") (pattern := reach) (by decide_cbv)).1
  rw [← Mettapedia.OSLF.MeTTaIL.MatchSpec.matchPattern_iff_matchRel, none] at matched
  exact List.not_mem_nil matched

/-- **Positive, after.** `Observe` is typed at `Graph`. -/
theorem observe_typed :
    SortedRewriting.RuleTyping namedSets (namedSets.rewrites.head (by decide_cbv)) BinderScope.empty
      (.base "Graph") :=
  SortedRewriting.ruleTyping_of_check (by decide_cbv)

/-- **Positive, after, compiled.** The compiled program of the elaborated language derives exactly the reference
steps from `(Reach #{A, B})`, and among them the step `Observe` takes to `(Seen #{A, B})`. -/
theorem namedSets_compiled : ∃ program, clausesOf namedSets [] = .ok program ∧
    (∀ w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr,
      Derives (premiseRelations RelationEnv.empty namedSets) program stepRelation (encode reach) w ↔
        ∃ t, w = encode t ∧ Step RelationEnv.empty namedSets reach t) ∧
    Derives (premiseRelations RelationEnv.empty namedSets) program stepRelation (encode reach) (encode seen) := by
  obtain ⟨program, computed⟩ := exists_of_isOk (r := clausesOf namedSets []) (by decide_cbv)
  have correspondence := fun w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr =>
    DemandRules.derives_step_iff (s := reach) (w := w) (EquationRules.Controls.empty_dataRows _)
    (EquationRules.LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide +kernel) _) (by decide +kernel)
  have publicStep := fun w => (correspondence w).trans (exists_congr fun t =>
    and_congr Iff.rfl (Mettapedia.OSLF.MeTTaIL.ReferenceStep.fixed_iff_step_of_transfers
      (L := namedSets) (s := reach) (by decide +kernel) (by decide +kernel) RelationEnv.empty t))
  refine ⟨program, computed, publicStep, (publicStep _).mpr ⟨_, rfl, .rule 0 [] [], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff RelationEnv.empty namedSets _).mp
    (by decide +kernel)

/-- **Nothing is lost.** The rules as written are kind separated. -/
theorem namedSetsBefore_separated : KindSeparated namedSetsBefore := kindSeparated_of_check (by decide_cbv)

/-- **Nothing is lost on object terms.** The rules as written type their redexes, vacuously, so every reference step
of them from an object term is a reference step of the elaborated language. -/
theorem namedSetsBefore_steps_kept {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (object : OpenPatternWellSorted namedSetsBefore free bound type source)
    (step : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step SortedRewritingControls.base namedSetsBefore source target) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step SortedRewritingControls.base namedSets source target := by
  have choice : WellSorted.CollectionChoiceDeterministic namedSetsBefore :=
    WellSorted.collectionChoiceDeterministic_of_check (by decide_cbv)
  have every : ∀ rule ∈ namedSetsBefore.rewrites, kindMismatch namedSetsBefore none rule.left = true := by
    decide_cbv
  have kept := step_rekindLanguage (signatures := []) (contexts := Set.univ) namedSetsBefore_valid choice
    (SortedRewritingControls.base_sorted _ _)
    (fun rule member => ruleTypesRedexes_of_kindMismatch namedSetsBefore_valid choice (every rule member))
    namedSetsBefore_separated
    (fun bindings premise => Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_language_independent
      RelationEnv.empty _ _ bindings premise) (Set.mem_univ bound) object step
  have same : rekindLanguage namedSetsBefore = namedSets := by decide_cbv
  rwa [same] at kept

/-! ## OrientedRho: a substitution chain -/

def oriented : LanguageDef.Source := module_language_view% OrientedRho.language.toOption

#guard OrientedRho.language.toOption == some oriented

def orientedCanonical : LanguageDef.Source := oriented.eraseBinderMetadata

/-- `OrientedRho`'s `RComm`, elaborated: each continuation is the chain `[Q/#0]([D/#0]P)`. -/
theorem orientedComm_substitutions :
    (oriented.rewrites[3]?.map fun rule => (rule.name, rule.right)) = some ("RComm", .collection .hashBag
      [.collection .hashSet
        [.apply "PAct" [.apply "Mult" [.fvar "A", .apply "Inv" [.fvar "B"]], .subst (.subst (.fvar "P") (.fvar "D"))
          (.fvar "Q")],
         .apply "PAct" [.apply "Mult" [.fvar "B", .apply "Inv" [.fvar "A"]], .subst (.subst (.fvar "P") (.fvar "D"))
          (.fvar "Q")]] none] (some "rest")) := by
  decide_cbv

/-- `RComm`, elaborated, in the canonical presentation. -/
def orientedComm : RewriteRule := orientedCanonical.rewrites[3]'(by decide_cbv)

theorem orientedComm_name : orientedComm.name = "RComm" := by decide_cbv

/-- The scope of `RComm`'s variables: the continuation `P` is captured under the received datum and code. -/
def orientedScope : BinderScope := fun key => if key = "P" then [.base "Data", .base "Proc"] else []

/-- **Positive, after.** `OrientedRho`'s `RComm` is typed at `Proc`. -/
theorem orientedComm_typed :
    SortedRewriting.RuleTyping orientedCanonical orientedComm orientedScope (.base "Proc") :=
  SortedRewriting.ruleTyping_of_check (by decide_cbv)

def one : Pattern := .apply "One" []

/-- `{(PInput @<0, 1> ^X.^d.(d . X)), (POutput @<0, 1> 0 ^ 1)}`. -/
def orientedRedex : Pattern :=
  .collection .hashBag [.apply "PInput" [.apply "NQuote" [zero, one],
      .lambda none (.lambda none (.apply "PAct" [.bvar 0, .bvar 1]))],
    .apply "POutput" [.apply "NQuote" [zero, one], zero, one]] none

/-- The continuation `1 . 0`, acted on by `1 * inv(1)`. -/
def orientedContinuation : Pattern := .apply "PAct" [.apply "Mult" [one, .apply "Inv" [one]], .apply "PAct" [one, zero]]

/-- **Positive, after.** `RComm` fires on its redex, substituting the received code and datum into the continuation
in each of the two summands, to an object term. -/
theorem oriented_reduct :
    reducts { orientedCanonical with «rewrites» := [orientedComm] } 3 orientedRedex =
      [.collection .hashBag [.collection .hashSet [orientedContinuation, orientedContinuation] none] none] ∧
    OpenPatternWellSorted orientedCanonical FreeTypeContext.empty [] (.base "Proc")
      (.collection .hashBag [.collection .hashSet [orientedContinuation, orientedContinuation] none] none) :=
  ⟨by decide_cbv, checkOpenPatternWellSorted_sound (by decide_cbv)⟩

#print axioms namedSets_loaded
#print axioms rholang_substitutes_written
#print axioms rholang_canonical
#print axioms rholangBefore_reduct
#print axioms rholangBefore_reduct_not_object
#print axioms rholang_reduct
#print axioms rholang_reduct_object
#print axioms rcomm_typed
#print axioms rholang_compiled
#print axioms namedSets_rekinds_written
#print axioms namedSetsBefore_observe_dead
#print axioms namedSetsBefore_not_compiled
#print axioms observe_typed
#print axioms namedSets_compiled
#print axioms namedSetsBefore_separated
#print axioms namedSetsBefore_steps_kept
#print axioms orientedComm_substitutions
#print axioms orientedComm_typed
#print axioms oriented_reduct

end Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRowsControls
