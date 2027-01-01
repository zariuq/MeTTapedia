module

public import Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT
public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls
public import Mettapedia.GSLT.LanguageDef.RewriteValidationBatch
public import Mettapedia.GSLT.Corpus.HOLRData
public import Mettapedia.GSLT.Corpus.MicromathKernel

/-!
# The checks on the authored corpus

Each presentation of the corpus is the certified view of an authored `.module` source (`Corpus`). At every sort it
declares, its canonical presentation passes the checks (`CompiledGSLT.checks`), so the compiler's output for it runs as
its sorted GSLT there (`CompiledGSLT.compile_correct_at`): the compiler outputs the run of a program whose moves from
the row of an object term are the sorted steps and sorted equation steps either way, whose reachability is reachability
modulo the equations, and which corresponds to the sorted GSLT on the transform step. This module holds what the census
shares: the checks that read no sort, decided once per presentation, validation row by row (`valid_of_rows`,
`decide_presentation_checks`), and those at a sort, by the kernel or by evaluation (`decide_by_evaluation`).

**The census.** Process calculi have their theorems in their own modules: ρ (`TypedEquationsProcessCalculi`), π
(`TypedEquationsPiCalculus`, and read by the capture convention in `DeclaredExchangeControls`), CCS, CCS with
replication and with recursion, and the two ambient calculi (`TypedEquationsProcessCalculi`,
`TypedEquationsReplicatedCCS`, `TypedEquationsRecursiveCCS`, `TypedEquationsAmbients`, and read by the capture
convention in `DeclaredCalculiControls`).

* **Pass at every declared sort:** `fullLambda`, `aliased`, `petri`, `guardedPetri`, `quantifiedWorkflow`,
  `namedSets` and `rholang` (`CorpusCollections`); `datalogIR`, `datalogLookup`, `datalogJoin`,
  `souffleGround`, `chrIR`, `chrGround` (`CorpusLogicPrograms`); `pythonSemantics`, `radix16`, `erlangData`,
  `erlangMailbox`, `erlangChannel`, `ocamlIR`, `ocamlMachine` (`CorpusMachines`); `byteScalars`, `byteValues`,
  `byteDecode`, `byteArithmetic`, `byteRecords`, `holPrefix` (`CorpusReaders`).
* **`univAlg`** passes at every declared sort over the supply of its constructors' labels; the empty supply
  is refused (`CorpusCollections.univAlg_emptySupply_refused`).
* The three Micromath admission constructors return a store. All its declared sorts pass the checks.
* `HOLRData.module` has the certified ordinary data presentation `Corpus.holRData` (`Corpus.holRData_loaded`).

The quoted views of `univAlg` and `rholang` have kernel certificates relating them to their respective module entries.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef (RewriteValidationCertificate.check
  RewriteValidationCertificate.validateRewrite_eq_nil_of_all)
open Totality (WellFormed Compilable)
open WellFormedCheck (compilable_of_checks not_wellFormed_of_refutes)
open CompiledGSLT (presentationChecks)
open Mettapedia.GSLT.Corpus (micromath micromath_canonical)

/-- **A presentation validates row by row**: its four name families are duplicate-free, its constructor and equation
rows validate, and its rewrites pass the structural certificate of rewrite validation. -/
theorem valid_of_rows {language : LanguageDef.Source}
    (names : language.typeNames.Nodup ∧ (language.terms.map (·.label)).Nodup ∧
      (language.equations.map (·.name)).Nodup ∧ (language.rewrites.map (·.name)).Nodup)
    (rows : (∀ term ∈ language.terms, language.validateTerm term = []) ∧
      ∀ equation ∈ language.equations, language.validateEquation equation = [])
    (rewrites : language.rewrites.all (RewriteValidationCertificate.check language) = true) :
    language.validate = [] :=
  LanguageDef.Source.validate_eq_nil_of_rows language names.1 names.2.1 names.2.2.1 names.2.2.2 rows.1 rows.2
    (RewriteValidationCertificate.validateRewrite_eq_nil_of_all names.2.1 rewrites)

/-- The sorts a presentation declares. -/
def declaredSorts (language : LanguageDef.Source) : List TypeExpr := language.typeNames.map TypeExpr.base

/-- Decide the checks of a presentation that read no sort part by part: validation row by row, the rest by the
kernel. -/
macro "decide_presentation_checks" : tactic => `(tactic| (
  simp only [presentationChecks, WellFormedCheck.checkWellFormed, Bool.and_eq_true, List.isEmpty_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv), ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩
  all_goals first | decide +kernel | decide_cbv))

/-- Decide a check by the kernel, or, where a well-founded definition stops the kernel, by evaluation through equation
lemmas. -/
macro "decide_by_evaluation" : tactic => `(tactic| first | decide +kernel | decide_cbv)

/-! ## Micromath store transitions -/

open Mettapedia.GSLT.Corpus (micromathSignatures)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

theorem micromath_compiledGSLT :
    ∀ type ∈ declaredSorts micromath,
      CompiledGSLT.RunsAsSortedGSLT RelationEnv.empty micromath micromath type [] :=
  CompiledGSLT.compile_correct_at (signatures := micromathSignatures) micromath_canonical
    (by decide_presentation_checks) (by decide_by_evaluation)
    (fun _ mem => absurd mem List.not_mem_nil) (EquationRules.Controls.empty_dataRows _)

/-- Changing the output sort of the three admission constructors makes their
rewrite rules cross sorts. No choice of relation signatures repairs this. -/
theorem command_to_store_refused (signatures : List LogicRelationDecl) :
    ¬ WellFormed signatures {micromath with terms := micromath.terms.map fun term =>
      if term.label ∈ ["AdmitProj1", "AdmitProj2", "AdmitRefl"] then {term with category := "MmCommand"} else term} :=
  not_wellFormed_of_refutes (by decide_cbv) signatures

theorem micromath_compilable : Compilable micromath := compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem micromath_compiles : ∃ rules, EquationRules.compile micromath [] = .ok rules := by
  have accepted : (EquationRules.clausesOf micromath []).isOk = true := by decide +kernel
  rw [EquationRules.compile_eq, micromath_canonical]
  cases computed : EquationRules.clausesOf micromath [] with
  | ok program => exact ⟨_, rfl⟩
  | error _ => rw [computed] at accepted; cases accepted

end Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus

#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.command_to_store_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.micromath_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.micromath_compiles
