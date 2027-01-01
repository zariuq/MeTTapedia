module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

@[expose] public section

/-!
# The sorted GSLT of the canonical presentation is the authored module's

The compiler reads the canonical presentation of a language, its binder display names erased, and its run is the sorted
GSLT of that presentation (`CompiledGSLT.compile_correct`). Binder display names are metadata, and the canonical
presentation keeps the authored grammar, so its object terms are the authored module's
(`CompiledGSLT.openPatternWellSorted_eraseBinderMetadata`). This module transports the rest of the GSLT's rewrites.

* **The sorted step reads a presentation only through its grammar and its rules** (`sortedStepAt_of_rules`), over a
  base evaluator that does not read the presentation, as the engine's does
  (`ContextualStep.engineBasePremises_language_independent`): matching and instantiation read no presentation, the
  typing of a rule reads the grammar (`BareCollectionSpelling.scopedHasType_of_terms_eq`), and so do the sorted
  bindings.
* **A language whose rules carry no binder display names takes the sorted steps of its canonical presentation**
  (`sortedStep_eraseBinderMetadata`).
* **The instances.** The presentations the compiler reads for π, CCS, CCS with replication and with recursion, and the
  two ambient calculi, their exchange declared, have the authored rules, so the sorted steps of their GSLTs are the
  authored calculi's (`pi_sortedStep_authored`, `ccs_sortedStep_authored`, `ccsRep_sortedStep_authored`,
  `ccsRec_sortedStep_authored`, `ambientComm_sortedStep_authored`, `ambientNu_sortedStep_authored`).

**What does not transport: equations with binder display names.** The sorted equation theory types an equation's sides
as written, and asks canonical binder metadata of them (`EquationSemantics.EquationTyping`, `RuleTyping.canonical`). An
authored equation both of whose sides carry binder display names, as π's restriction exchange and scope extrusion do,
therefore has no sorted instance in the authored presentation, in either orientation, while its canonical form has the
instances the compiler compiles. So the equations of the sorted GSLT are those of the canonical presentation: the
authored equations with their display names erased, the exchange read under its declaration. For the authored
presentation's own equation theory to agree, the sorted equation theory would have to read an equation through its
canonical form.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator engineBasePremises
  engineBasePremises_language_independent)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (SortedStep SortedStepAt SortedPremiseAt SortedPremisesAt
  SortedForAllAt sortedForAllAt_iff RuleTyping)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings)
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (scopedHasType_of_terms_eq)
open CompiledGSLT (openPatternWellSorted_of_terms)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)

/-- **The sorted step reads a presentation only through its grammar and its rules**, over a base evaluator that does
not read the presentation: two presentations with one grammar and one list of rules take the same sorted steps. -/
theorem sortedStepAt_of_rules {base : BasePremiseEvaluator}
    (independent : ∀ first second bindings premise, base first bindings premise = base second bindings premise)
    {first second : LanguageDef.Source} (terms : first.terms = second.terms) (rewrites : first.rewrites = second.rewrites)
    {free : FreeTypeContext} {fuel : ℕ} :
    ∀ {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
      SortedStepAt base first free fuel bound type source target →
        SortedStepAt base second free fuel bound type source target := by
  induction fuel with
  | zero => intro _ _ _ _ step; cases step
  | succ fuel inductionHypothesis =>
      have premise : ∀ {premise : Premise} {initial final : Bindings},
          SortedPremiseAt base first free fuel initial premise final →
            SortedPremiseAt base second free fuel initial premise final := by
        intro premise
        induction premise with
        | freshness _ =>
            intro _ _ evidence
            cases evidence with
            | freshness member => exact .freshness (independent first second _ _ ▸ member)
        | relationQuery _ _ =>
            intro _ _ evidence
            cases evidence with
            | relationQuery member => exact .relationQuery (independent first second _ _ ▸ member)
        | congruence _ _ =>
            intro _ _ evidence
            cases evidence with
            | congruence inner matched merged => exact .congruence (inductionHypothesis inner) matched merged
        | scopedStep _ =>
            intro _ _ evidence
            cases evidence with
            | scopedRoot root formed inner matched merged =>
                exact .scopedRoot root ((openPatternWellSorted_of_terms terms).mp formed)
                  (inductionHypothesis inner) matched merged
        | forAll _ _ _ bodyHypothesis =>
            intro _ _ evidence
            cases evidence with
            | forAll found bodies =>
                exact .forAll found (sortedForAllAt_iff.mpr fun element inside =>
                  (sortedForAllAt_iff.mp bodies element inside).imp fun _ => bodyHypothesis)
      have premises : ∀ {initial final : Bindings} {premises : List Premise},
          SortedPremisesAt base first free fuel initial premises final →
            SortedPremisesAt base second free fuel initial premises final := by
        intro initial final premises evidence
        induction premises generalizing initial final with
        | nil =>
            cases evidence
            exact .nil _
        | cons head tail tailHypothesis =>
            cases evidence with
            | cons firstPremise rest => exact .cons (premise firstPremise) (tailHypothesis rest)
      intro _ _ _ _ step
      cases step with
      | rule member matched evidence typed sorted spliced applied =>
          exact .rule (rewrites ▸ member) matched (premises evidence)
            ⟨scopedHasType_of_terms_eq terms typed.left, scopedHasType_of_terms_eq terms typed.right,
              typed.canonical⟩
            (fun name declaredType declared => (openPatternWellSorted_of_terms terms).mp
              (sorted name declaredType declared))
            spliced applied

/-- Two presentations with one grammar and one list of rules take the same sorted steps, in every relation
environment. -/
theorem sortedStep_of_rules {relEnv : RelationEnv} {first second : LanguageDef.Source} (terms : first.terms = second.terms)
    (rewrites : first.rewrites = second.rewrites) {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) first free bound type source target ↔
      SortedStep (engineBasePremises relEnv) second free bound type source target :=
  ⟨fun ⟨fuel, step⟩ => ⟨fuel, sortedStepAt_of_rules (engineBasePremises_language_independent relEnv) terms
      rewrites step⟩,
    fun ⟨fuel, step⟩ => ⟨fuel, sortedStepAt_of_rules (engineBasePremises_language_independent relEnv) terms.symm
      rewrites.symm step⟩⟩

/-- **A language whose rules carry no binder display names takes the sorted steps of its canonical presentation**, in
every relation environment. -/
theorem sortedStep_eraseBinderMetadata {relEnv : RelationEnv} {language : LanguageDef.Source}
    (canonicalRules : language.rewrites.map RewriteRule.eraseBinderMetadata = language.rewrites)
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) language.eraseBinderMetadata free bound type source target ↔
      SortedStep (engineBasePremises relEnv) language free bound type source target :=
  sortedStep_of_rules (first := language.eraseBinderMetadata) (second := language) rfl canonicalRules

/-! ## The calculi -/

open Mettapedia.GSLT.Corpus (pi ccs ccsRep ccsRec ambientComm ambientNu)
open TypedEquationsPiCalculus (piDeclaredCanonical piDeclaredCanonical_authored)
open TypedEquationsProcessCalculi (ccsDeclaredCanonical ccsDeclaredCanonical_authored)
open TypedEquationsReplicatedCCS (ccsRepDeclaredCanonical ccsRepDeclaredCanonical_authored)
open TypedEquationsRecursiveCCS (ccsRecDeclaredCanonical ccsRecDeclaredCanonical_authored)
open TypedEquationsAmbients (ambientCommDeclaredCanonical ambientCommDeclaredCanonical_authored
  ambientNuDeclaredCanonical ambientNuDeclaredCanonical_authored)

/-- **The sorted steps of π's GSLT are π's**: the presentation the compiler reads has π's grammar and rules. -/
theorem pi_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) piDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) pi free bound type source target :=
  sortedStep_of_rules piDeclaredCanonical_authored.1 piDeclaredCanonical_authored.2

theorem ccs_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) ccsDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) ccs free bound type source target :=
  sortedStep_of_rules ccsDeclaredCanonical_authored.1 ccsDeclaredCanonical_authored.2

theorem ccsRep_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) ccsRepDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) ccsRep free bound type source target :=
  sortedStep_of_rules ccsRepDeclaredCanonical_authored.1 ccsRepDeclaredCanonical_authored.2

theorem ccsRec_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) ccsRecDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) ccsRec free bound type source target :=
  sortedStep_of_rules ccsRecDeclaredCanonical_authored.1 ccsRecDeclaredCanonical_authored.2

theorem ambientComm_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) ambientCommDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) ambientComm free bound type source target :=
  sortedStep_of_rules ambientCommDeclaredCanonical_authored.1 ambientCommDeclaredCanonical_authored.2

theorem ambientNu_sortedStep_authored {relEnv : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} :
    SortedStep (engineBasePremises relEnv) ambientNuDeclaredCanonical free bound type source target ↔
      SortedStep (engineBasePremises relEnv) ambientNu free bound type source target :=
  sortedStep_of_rules ambientNuDeclaredCanonical_authored.1 ambientNuDeclaredCanonical_authored.2

end Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT

