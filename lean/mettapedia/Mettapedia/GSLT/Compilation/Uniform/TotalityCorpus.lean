import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck
import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.RewriteValidationBatch

/-!
# Totality on the authored corpus

Each presentation here is read from its authored `.module` source (`X_loaded`), with the relation signatures
elaboration infers for its queries (`X_signatures`). Its canonical presentation (`X_canonical`) is well-formed,
decided by the checkers (`WellFormedCheck.wellFormed_of_checks`): its validation row by row (`valid_of_rows`), and
the sorted theory's reading of every rule and equation of it. It is compilable, decided by the checker of the shapes
the compiler reads (`WellFormedCheck.compilable_of_checks`, `X_compilable`). So the compiler is total on it
(`X_total`, `Totality.compile_total`): its clauses are computed for every supply, with no refusal.

* **Process calculi**: π with its structural congruence (`pi`), mobile ambients with communication (`ambientComm`),
  and CCS with recursion through a queried relation of process bodies (`ccsRec`).
* **Petri nets and collections**: a net over a bag of places (`petri`), a transition inside a nested bag, guarded
  by a query (`guardedPetri`), and a workflow whose rules quantify a query over the elements of a vector, its witness
  `Y` local to the quantified body, bound inside it once per element (`quantifiedWorkflow`), and a rule over sets of
  nodes written as set literals (`namedSets`).
* **The λ-calculus** with its congruences, one of them under the binder (`fullLambda`).
* **Datalog and Soufflé**: a join of an intermediate representation (`datalogJoin`), and the ground kernel of
  Soufflé, whose rule tests every fact of a body under a quantified step premise (`souffleGround`).
* **Constraint handling rules**: the ground kernel of CHR (`chrGround`).
* **Python**: the semantics of the Python fragment (`pythonSemantics`).
* **Erlang and OCaml machines**: the Erlang mailbox and channel machines (`erlangMailbox`, `erlangChannel`), and the
  OCaml machine with its primitive and pattern-failure queries (`ocamlMachine`).
* **Readers**: byte values (`byteValues`) and the HOL prefix reader (`holPrefix`).

**Not well-formed**, refuted against every set of signatures (`WellFormedCheck.not_wellFormed_of_refutes`):

* `micromath`: three rules rewrite a command into a store, so the roots of their sides determine no common sort. It is
  compilable, and the compiler accepts it (`micromath_compilable`, `micromath_compiles`): the compiler does not read
  the sorts of rules, and the correctness theorems, which ask well-formedness, do not reach it.

**The census**, each entry a theorem here:

| presentation | well-formed | compilable | compiles |
| --- | --- | --- | --- |
| `pi`, `ambientComm`, `ccsRec` | yes | yes | yes |
| `petri`, `guardedPetri`, `quantifiedWorkflow`, `namedSets` | yes | yes | yes |
| `fullLambda` | yes | yes | yes |
| `datalogJoin`, `souffleGround` | yes | yes | yes |
| `chrGround` | yes | yes | yes |
| `pythonSemantics` | yes | yes | yes |
| `erlangMailbox`, `erlangChannel`, `ocamlMachine` | yes | yes | yes |
| `byteValues`, `holPrefix` | yes | yes | yes |
| `micromath` | no | yes | yes |
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
open Mettapedia.GSLT.LanguageDef (RewriteValidationCertificate.check
  RewriteValidationCertificate.validateRewrite_eq_nil_of_all)
open Totality (WellFormed Compilable compile_total)
open WellFormedCheck (wellFormed_of_checks compilable_of_checks not_wellFormed_of_refutes)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (bodyLocalNames premiseContext instanceContext)

private instance : DecidableEq LanguageDef := fun first second => by
  cases first
  cases second
  exact decidable_of_iff' _ (Iff.of_eq (LanguageDef.mk.injEq _ _ _ _ _ _ _ _ _ _))

/-- **A presentation validates row by row**: its four name families are duplicate-free, its constructor and equation
rows validate, and its rewrites pass the structural certificate of rewrite validation. -/
theorem valid_of_rows {language : LanguageDef}
    (names : language.typeNames.Nodup ∧ (language.terms.map (·.label)).Nodup ∧
      (language.equations.map (·.name)).Nodup ∧ (language.rewrites.map (·.name)).Nodup)
    (rows : (∀ term ∈ language.terms, language.validateTerm term = []) ∧
      ∀ equation ∈ language.equations, language.validateEquation equation = [])
    (rewrites : language.rewrites.all (RewriteValidationCertificate.check language) = true) :
    language.validate = [] :=
  LanguageDef.validate_eq_nil_of_rows language names.1 names.2.1 names.2.2.1 names.2.2.2 rows.1 rows.2
    (RewriteValidationCertificate.validateRewrite_eq_nil_of_all names.2.1 rewrites)

/-! ## Process calculi -/

namespace SourcePi
#module_file "../../../../artifacts/oslf-languages/Pi.module"
end SourcePi

/-- `Pi.module`, read from its module source. -/
def pi : LanguageDef :=
  module_language_view% SourcePi.PiCalc.language.toOption

theorem pi_loaded :
    SourcePi.PiCalc.language.toOption = some pi := by
  decide +kernel

/-- The relation signatures inferred for the queries of `pi`. -/
def piSignatures : List LogicRelationDecl :=
  []

theorem pi_signatures :
    SourcePi.PiCalc.relations.toOption = some piSignatures := by
  decide +kernel

/-- The canonical presentation of `pi`. -/
def piCanonical : LanguageDef :=
  module_language_view% (some pi.eraseBinderMetadata)

theorem pi_canonical : pi.eraseBinderMetadata = piCanonical := by decide_cbv

theorem pi_wellFormed : WellFormed piSignatures pi.eraseBinderMetadata := by
  rw [pi_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem pi_compilable : Compilable pi.eraseBinderMetadata := by
  rw [pi_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem pi_total (supply : List String) :
    ∃ rules, EquationRules.compile pi supply = .ok rules :=
  compile_total pi_wellFormed pi_compilable supply

namespace SourceAmbientComm
#module_file "../../../../artifacts/oslf-languages/AmbientComm.module"
end SourceAmbientComm

/-- `AmbientComm.module`, read from its module source. -/
def ambientComm : LanguageDef :=
  module_language_view% SourceAmbientComm.MobileAmbientsComm.language.toOption

theorem ambientComm_loaded :
    SourceAmbientComm.MobileAmbientsComm.language.toOption = some ambientComm := by
  decide +kernel

/-- The relation signatures inferred for the queries of `ambientComm`. -/
def ambientCommSignatures : List LogicRelationDecl :=
  []

theorem ambientComm_signatures :
    SourceAmbientComm.MobileAmbientsComm.relations.toOption = some ambientCommSignatures := by
  decide +kernel

/-- The canonical presentation of `ambientComm`. -/
def ambientCommCanonical : LanguageDef :=
  module_language_view% (some ambientComm.eraseBinderMetadata)

theorem ambientComm_canonical : ambientComm.eraseBinderMetadata = ambientCommCanonical := by decide_cbv

theorem ambientComm_wellFormed : WellFormed ambientCommSignatures ambientComm.eraseBinderMetadata := by
  rw [ambientComm_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem ambientComm_compilable : Compilable ambientComm.eraseBinderMetadata := by
  rw [ambientComm_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem ambientComm_total (supply : List String) :
    ∃ rules, EquationRules.compile ambientComm supply = .ok rules :=
  compile_total ambientComm_wellFormed ambientComm_compilable supply

namespace SourceCcsRec
#module_file "../../../../artifacts/oslf-languages/CCSRec.module"
end SourceCcsRec

/-- `CCSRec.module`, read from its module source. -/
def ccsRec : LanguageDef :=
  module_language_view% SourceCcsRec.CCSRec.language.toOption

theorem ccsRec_loaded :
    SourceCcsRec.CCSRec.language.toOption = some ccsRec := by
  decide +kernel

/-- The relation signatures inferred for the queries of `ccsRec`. -/
def ccsRecSignatures : List LogicRelationDecl :=
  [{ name := "Body", argTypes := [.base "Const", .base "Args", .base "Proc"] }]

theorem ccsRec_signatures :
    SourceCcsRec.CCSRec.relations.toOption = some ccsRecSignatures := by
  decide +kernel

/-- The canonical presentation of `ccsRec`. -/
def ccsRecCanonical : LanguageDef :=
  module_language_view% (some ccsRec.eraseBinderMetadata)

theorem ccsRec_canonical : ccsRec.eraseBinderMetadata = ccsRecCanonical := by decide_cbv

theorem ccsRec_wellFormed : WellFormed ccsRecSignatures ccsRec.eraseBinderMetadata := by
  rw [ccsRec_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem ccsRec_compilable : Compilable ccsRec.eraseBinderMetadata := by
  rw [ccsRec_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem ccsRec_total (supply : List String) :
    ∃ rules, EquationRules.compile ccsRec supply = .ok rules :=
  compile_total ccsRec_wellFormed ccsRec_compilable supply

/-! ## Petri nets and collections -/

namespace SourcePetri
#module_file "../../../../../../metta/gslt/module/CollectionPetri.module"
end SourcePetri

/-- `CollectionPetri.module`, read from its module source. -/
def petri : LanguageDef :=
  module_language_view% SourcePetri.CollectionPetri.language.toOption

theorem petri_loaded :
    SourcePetri.CollectionPetri.language.toOption = some petri := by
  decide +kernel

/-- The relation signatures inferred for the queries of `petri`. -/
def petriSignatures : List LogicRelationDecl :=
  []

theorem petri_signatures :
    SourcePetri.CollectionPetri.relations.toOption = some petriSignatures := by
  decide +kernel

/-- The canonical presentation of `petri`. -/
def petriCanonical : LanguageDef :=
  module_language_view% (some petri.eraseBinderMetadata)

theorem petri_canonical : petri.eraseBinderMetadata = petriCanonical := by decide_cbv

theorem petri_wellFormed : WellFormed petriSignatures petri.eraseBinderMetadata := by
  rw [petri_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem petri_compilable : Compilable petri.eraseBinderMetadata := by
  rw [petri_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem petri_total (supply : List String) :
    ∃ rules, EquationRules.compile petri supply = .ok rules :=
  compile_total petri_wellFormed petri_compilable supply

namespace SourceGuardedPetri
#module_file "../../../../../../metta/gslt/module/CollectionNestedGuardedPetri.module"
end SourceGuardedPetri

/-- `CollectionNestedGuardedPetri.module`, read from its module source. -/
def guardedPetri : LanguageDef :=
  module_language_view% SourceGuardedPetri.CollectionNestedGuardedPetri.language.toOption

theorem guardedPetri_loaded :
    SourceGuardedPetri.CollectionNestedGuardedPetri.language.toOption = some guardedPetri := by
  decide +kernel

/-- The relation signatures inferred for the queries of `guardedPetri`. -/
def guardedPetriSignatures : List LogicRelationDecl :=
  [{ name := "permit", argTypes := [] }]

theorem guardedPetri_signatures :
    SourceGuardedPetri.CollectionNestedGuardedPetri.relations.toOption = some guardedPetriSignatures := by
  decide +kernel

/-- The canonical presentation of `guardedPetri`. -/
def guardedPetriCanonical : LanguageDef :=
  module_language_view% (some guardedPetri.eraseBinderMetadata)

theorem guardedPetri_canonical : guardedPetri.eraseBinderMetadata = guardedPetriCanonical := by decide_cbv

theorem guardedPetri_wellFormed : WellFormed guardedPetriSignatures guardedPetri.eraseBinderMetadata := by
  rw [guardedPetri_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem guardedPetri_compilable : Compilable guardedPetri.eraseBinderMetadata := by
  rw [guardedPetri_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem guardedPetri_total (supply : List String) :
    ∃ rules, EquationRules.compile guardedPetri supply = .ok rules :=
  compile_total guardedPetri_wellFormed guardedPetri_compilable supply

namespace SourceQuantifiedWorkflow
#module_file "../../../../../../metta/gslt/module/CollectionQuantifiedWorkflow.module"
end SourceQuantifiedWorkflow

/-- `CollectionQuantifiedWorkflow.module`, read from its module source. -/
def quantifiedWorkflow : LanguageDef :=
  module_language_view% SourceQuantifiedWorkflow.CollectionQuantifiedWorkflow.language.toOption

theorem quantifiedWorkflow_loaded :
    SourceQuantifiedWorkflow.CollectionQuantifiedWorkflow.language.toOption = some quantifiedWorkflow := by
  decide +kernel

/-- The relation signatures inferred for the queries of `quantifiedWorkflow`. -/
def quantifiedWorkflowSignatures : List LogicRelationDecl :=
  [{ name := "share", argTypes := [.base "Term", .base "Term"] }]

theorem quantifiedWorkflow_signatures :
    SourceQuantifiedWorkflow.CollectionQuantifiedWorkflow.relations.toOption = some quantifiedWorkflowSignatures := by
  decide +kernel

/-- The canonical presentation of `quantifiedWorkflow`. -/
def quantifiedWorkflowCanonical : LanguageDef :=
  module_language_view% (some quantifiedWorkflow.eraseBinderMetadata)

theorem quantifiedWorkflow_canonical : quantifiedWorkflow.eraseBinderMetadata = quantifiedWorkflowCanonical := by
  decide_cbv

/-- **The witness `Y` is local to the quantified bodies**: each rule's premises are typed over it, its instances do
not hold it. -/
theorem quantifiedWorkflow_witness_local : ∀ rule ∈ quantifiedWorkflowCanonical.rewrites,
    "Y" ∈ bodyLocalNames rule ∧ ("Y", TypeExpr.base "Term") ∈ premiseContext rule ∧
      "Y" ∉ (instanceContext rule).map Prod.fst := by
  decide +kernel

theorem quantifiedWorkflow_wellFormed :
    WellFormed quantifiedWorkflowSignatures quantifiedWorkflow.eraseBinderMetadata := by
  rw [quantifiedWorkflow_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem quantifiedWorkflow_compilable : Compilable quantifiedWorkflow.eraseBinderMetadata := by
  rw [quantifiedWorkflow_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem quantifiedWorkflow_total (supply : List String) :
    ∃ rules, EquationRules.compile quantifiedWorkflow supply = .ok rules :=
  compile_total quantifiedWorkflow_wellFormed quantifiedWorkflow_compilable supply

namespace SourceNamedSets
#module_file "../../../../../../metta/gslt/module/CollectionNamedSets.module"
end SourceNamedSets

/-- `CollectionNamedSets.module`, read from its module source. -/
def namedSets : LanguageDef :=
  module_language_view% SourceNamedSets.CollectionNamedSets.language.toOption

theorem namedSets_loaded :
    SourceNamedSets.CollectionNamedSets.language.toOption = some namedSets := by
  decide +kernel

/-- The canonical presentation of `namedSets`. -/
def namedSetsCanonical : LanguageDef :=
  module_language_view% (some namedSets.eraseBinderMetadata)

theorem namedSets_canonical : namedSets.eraseBinderMetadata = namedSetsCanonical := by decide_cbv

theorem namedSets_wellFormed : WellFormed [] namedSets.eraseBinderMetadata := by
  rw [namedSets_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide_cbv) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem namedSets_compilable : Compilable namedSets.eraseBinderMetadata := by
  rw [namedSets_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem namedSets_total (supply : List String) :
    ∃ rules, EquationRules.compile namedSets supply = .ok rules :=
  compile_total namedSets_wellFormed namedSets_compilable supply

/-! ## The λ-calculus -/

namespace SourceFullLambda
#module_file "../../../../artifacts/oslf-languages/FullLambda.module"
end SourceFullLambda

/-- `FullLambda.module`, read from its module source. -/
def fullLambda : LanguageDef :=
  module_language_view% SourceFullLambda.FullLambda.language.toOption

theorem fullLambda_loaded :
    SourceFullLambda.FullLambda.language.toOption = some fullLambda := by
  decide +kernel

/-- The relation signatures inferred for the queries of `fullLambda`. -/
def fullLambdaSignatures : List LogicRelationDecl :=
  []

theorem fullLambda_signatures :
    SourceFullLambda.FullLambda.relations.toOption = some fullLambdaSignatures := by
  decide +kernel

/-- The canonical presentation of `fullLambda`. -/
def fullLambdaCanonical : LanguageDef :=
  module_language_view% (some fullLambda.eraseBinderMetadata)

theorem fullLambda_canonical : fullLambda.eraseBinderMetadata = fullLambdaCanonical := by decide_cbv

theorem fullLambda_wellFormed : WellFormed fullLambdaSignatures fullLambda.eraseBinderMetadata := by
  rw [fullLambda_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem fullLambda_compilable : Compilable fullLambda.eraseBinderMetadata := by
  rw [fullLambda_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem fullLambda_total (supply : List String) :
    ∃ rules, EquationRules.compile fullLambda supply = .ok rules :=
  compile_total fullLambda_wellFormed fullLambda_compilable supply

/-! ## Datalog and Soufflé -/

namespace SourceDatalogJoin
#module_file "../../../../../../metta/gslt/module/DatalogIR.module"
#module_file "../../../../../../metta/gslt/module/DatalogIRLookup.module"
#module_file "../../../../../../metta/gslt/module/DatalogIRJoin.module"
end SourceDatalogJoin

/-- `DatalogIRJoin.module`, read from its module source. -/
def datalogJoin : LanguageDef :=
  module_language_view% SourceDatalogJoin.DatalogIRJoin.language.toOption

theorem datalogJoin_loaded :
    SourceDatalogJoin.DatalogIRJoin.language.toOption = some datalogJoin := by
  decide +kernel

/-- The relation signatures inferred for the queries of `datalogJoin`. -/
def datalogJoinSignatures : List LogicRelationDecl :=
  []

theorem datalogJoin_signatures :
    SourceDatalogJoin.DatalogIRJoin.relations.toOption = some datalogJoinSignatures := by
  decide +kernel

/-- The canonical presentation of `datalogJoin`. -/
def datalogJoinCanonical : LanguageDef :=
  module_language_view% (some datalogJoin.eraseBinderMetadata)

theorem datalogJoin_canonical : datalogJoin.eraseBinderMetadata = datalogJoinCanonical := by decide_cbv

theorem datalogJoin_wellFormed : WellFormed datalogJoinSignatures datalogJoin.eraseBinderMetadata := by
  rw [datalogJoin_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem datalogJoin_compilable : Compilable datalogJoin.eraseBinderMetadata := by
  rw [datalogJoin_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem datalogJoin_total (supply : List String) :
    ∃ rules, EquationRules.compile datalogJoin supply = .ok rules :=
  compile_total datalogJoin_wellFormed datalogJoin_compilable supply

namespace SourceSouffleGround
#module_file "../../../../../../metta/gslt/module/gold/SouffleDatalog/GroundKernel.module"
end SourceSouffleGround

/-- `GroundKernel.module`, read from its module source. -/
def souffleGround : LanguageDef :=
  module_language_view% SourceSouffleGround.GroundKernel.language.toOption

theorem souffleGround_loaded :
    SourceSouffleGround.GroundKernel.language.toOption = some souffleGround := by
  decide +kernel

/-- The relation signatures inferred for the queries of `souffleGround`. -/
def souffleGroundSignatures : List LogicRelationDecl :=
  []

theorem souffleGround_signatures :
    SourceSouffleGround.GroundKernel.relations.toOption = some souffleGroundSignatures := by
  decide +kernel

/-- The canonical presentation of `souffleGround`. -/
def souffleGroundCanonical : LanguageDef :=
  module_language_view% (some souffleGround.eraseBinderMetadata)

theorem souffleGround_canonical : souffleGround.eraseBinderMetadata = souffleGroundCanonical := by decide_cbv

theorem souffleGround_wellFormed : WellFormed souffleGroundSignatures souffleGround.eraseBinderMetadata := by
  rw [souffleGround_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem souffleGround_compilable : Compilable souffleGround.eraseBinderMetadata := by
  rw [souffleGround_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem souffleGround_total (supply : List String) :
    ∃ rules, EquationRules.compile souffleGround supply = .ok rules :=
  compile_total souffleGround_wellFormed souffleGround_compilable supply

/-! ## Constraint handling rules -/

namespace SourceChrGround
#module_file "../../../../../../metta/gslt/module/CHRIR.module"
#module_file "../../../../../../metta/gslt/module/CHRGroundKernel.module"
end SourceChrGround

/-- `CHRGroundKernel.module`, read from its module source. -/
def chrGround : LanguageDef :=
  module_language_view% SourceChrGround.CHRGroundKernel.language.toOption

theorem chrGround_loaded :
    SourceChrGround.CHRGroundKernel.language.toOption = some chrGround := by
  decide +kernel

/-- The relation signatures inferred for the queries of `chrGround`. -/
def chrGroundSignatures : List LogicRelationDecl :=
  []

theorem chrGround_signatures :
    SourceChrGround.CHRGroundKernel.relations.toOption = some chrGroundSignatures := by
  decide +kernel

/-- The canonical presentation of `chrGround`. -/
def chrGroundCanonical : LanguageDef :=
  module_language_view% (some chrGround.eraseBinderMetadata)

theorem chrGround_canonical : chrGround.eraseBinderMetadata = chrGroundCanonical := by decide_cbv

theorem chrGround_wellFormed : WellFormed chrGroundSignatures chrGround.eraseBinderMetadata := by
  rw [chrGround_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide_cbv) (by decide +kernel)

theorem chrGround_compilable : Compilable chrGround.eraseBinderMetadata := by
  rw [chrGround_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

theorem chrGround_total (supply : List String) :
    ∃ rules, EquationRules.compile chrGround supply = .ok rules :=
  compile_total chrGround_wellFormed chrGround_compilable supply

/-! ## Python -/

namespace SourcePythonSemantics
#module_file "../../../../../../metta/gslt/module/gold/Python/Semantics.module"
end SourcePythonSemantics

/-- `Semantics.module`, read from its module source. -/
def pythonSemantics : LanguageDef :=
  module_language_view% SourcePythonSemantics.PythonSemanticsGSLT.language.toOption

theorem pythonSemantics_loaded :
    SourcePythonSemantics.PythonSemanticsGSLT.language.toOption = some pythonSemantics := by
  decide +kernel

/-- The relation signatures inferred for the queries of `pythonSemantics`. -/
def pythonSemanticsSignatures : List LogicRelationDecl :=
  []

theorem pythonSemantics_signatures :
    SourcePythonSemantics.PythonSemanticsGSLT.relations.toOption = some pythonSemanticsSignatures := by
  decide +kernel

/-- The canonical presentation of `pythonSemantics`. -/
def pythonSemanticsCanonical : LanguageDef :=
  module_language_view% (some pythonSemantics.eraseBinderMetadata)

theorem pythonSemantics_canonical : pythonSemantics.eraseBinderMetadata = pythonSemanticsCanonical := by decide_cbv

theorem pythonSemantics_wellFormed : WellFormed pythonSemanticsSignatures pythonSemantics.eraseBinderMetadata := by
  rw [pythonSemantics_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem pythonSemantics_compilable : Compilable pythonSemantics.eraseBinderMetadata := by
  rw [pythonSemantics_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem pythonSemantics_total (supply : List String) :
    ∃ rules, EquationRules.compile pythonSemantics supply = .ok rules :=
  compile_total pythonSemantics_wellFormed pythonSemantics_compilable supply

/-! ## Erlang and OCaml machines -/

namespace SourceErlangMailbox
#module_file "../../../../../../metta/gslt/module/Radix16.module"
#module_file "../../../../../../metta/gslt/module/ErlangData.module"
#module_file "../../../../../../metta/gslt/module/ErlangMailbox.module"
end SourceErlangMailbox

/-- `ErlangMailbox.module`, read from its module source. -/
def erlangMailbox : LanguageDef :=
  module_language_view% SourceErlangMailbox.ErlangMailbox.language.toOption

theorem erlangMailbox_loaded :
    SourceErlangMailbox.ErlangMailbox.language.toOption = some erlangMailbox := by
  decide +kernel

/-- The relation signatures inferred for the queries of `erlangMailbox`. -/
def erlangMailboxSignatures : List LogicRelationDecl :=
  []

theorem erlangMailbox_signatures :
    SourceErlangMailbox.ErlangMailbox.relations.toOption = some erlangMailboxSignatures := by
  decide +kernel

/-- The canonical presentation of `erlangMailbox`. -/
def erlangMailboxCanonical : LanguageDef :=
  module_language_view% (some erlangMailbox.eraseBinderMetadata)

theorem erlangMailbox_canonical : erlangMailbox.eraseBinderMetadata = erlangMailboxCanonical := by decide_cbv

theorem erlangMailbox_wellFormed : WellFormed erlangMailboxSignatures erlangMailbox.eraseBinderMetadata := by
  rw [erlangMailbox_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem erlangMailbox_compilable : Compilable erlangMailbox.eraseBinderMetadata := by
  rw [erlangMailbox_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem erlangMailbox_total (supply : List String) :
    ∃ rules, EquationRules.compile erlangMailbox supply = .ok rules :=
  compile_total erlangMailbox_wellFormed erlangMailbox_compilable supply

namespace SourceErlangChannel
#module_file "../../../../../../metta/gslt/module/Radix16.module"
#module_file "../../../../../../metta/gslt/module/ErlangData.module"
#module_file "../../../../../../metta/gslt/module/ErlangMailbox.module"
#module_file "../../../../../../metta/gslt/module/ErlangChannel.module"
end SourceErlangChannel

/-- `ErlangChannel.module`, read from its module source. -/
def erlangChannel : LanguageDef :=
  module_language_view% SourceErlangChannel.ErlangChannel.language.toOption

theorem erlangChannel_loaded :
    SourceErlangChannel.ErlangChannel.language.toOption = some erlangChannel := by
  decide +kernel

/-- The relation signatures inferred for the queries of `erlangChannel`. -/
def erlangChannelSignatures : List LogicRelationDecl :=
  []

theorem erlangChannel_signatures :
    SourceErlangChannel.ErlangChannel.relations.toOption = some erlangChannelSignatures := by
  decide +kernel

/-- The canonical presentation of `erlangChannel`. -/
def erlangChannelCanonical : LanguageDef :=
  module_language_view% (some erlangChannel.eraseBinderMetadata)

theorem erlangChannel_canonical : erlangChannel.eraseBinderMetadata = erlangChannelCanonical := by decide_cbv

theorem erlangChannel_wellFormed : WellFormed erlangChannelSignatures erlangChannel.eraseBinderMetadata := by
  rw [erlangChannel_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem erlangChannel_compilable : Compilable erlangChannel.eraseBinderMetadata := by
  rw [erlangChannel_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem erlangChannel_total (supply : List String) :
    ∃ rules, EquationRules.compile erlangChannel supply = .ok rules :=
  compile_total erlangChannel_wellFormed erlangChannel_compilable supply

namespace SourceOcamlMachine
#module_file "../../../../../../metta/gslt/module/Radix16.module"
#module_file "../../../../../../metta/gslt/module/OCamlIR.module"
#module_file "../../../../../../metta/gslt/module/OCamlMachine.module"
end SourceOcamlMachine

/-- `OCamlMachine.module`, read from its module source. -/
def ocamlMachine : LanguageDef :=
  module_language_view% SourceOcamlMachine.OCamlMachine.language.toOption

theorem ocamlMachine_loaded :
    SourceOcamlMachine.OCamlMachine.language.toOption = some ocamlMachine := by
  decide +kernel

/-- The relation signatures inferred for the queries of `ocamlMachine`. -/
def ocamlMachineSignatures : List LogicRelationDecl :=
  [{ name := "ml-primitive", argTypes := [.base "MlPrimitive", .base "MlValues", .base "MlPrimitiveResult"] },
    { name := "ml-pattern-failure", argTypes := [.base "MlPattern", .base "MlValue"] }]

theorem ocamlMachine_signatures :
    SourceOcamlMachine.OCamlMachine.relations.toOption = some ocamlMachineSignatures := by
  decide +kernel

/-- The canonical presentation of `ocamlMachine`. -/
def ocamlMachineCanonical : LanguageDef :=
  module_language_view% (some ocamlMachine.eraseBinderMetadata)

theorem ocamlMachine_canonical : ocamlMachine.eraseBinderMetadata = ocamlMachineCanonical := by decide_cbv

set_option maxHeartbeats 16000000 in
theorem ocamlMachine_wellFormed : WellFormed ocamlMachineSignatures ocamlMachine.eraseBinderMetadata := by
  rw [ocamlMachine_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem ocamlMachine_compilable : Compilable ocamlMachine.eraseBinderMetadata := by
  rw [ocamlMachine_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem ocamlMachine_total (supply : List String) :
    ∃ rules, EquationRules.compile ocamlMachine supply = .ok rules :=
  compile_total ocamlMachine_wellFormed ocamlMachine_compilable supply

/-! ## Readers -/

namespace SourceByteValues
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteScalars.module"
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteValues.module"
end SourceByteValues

/-- `ByteValues.module`, read from its module source. -/
def byteValues : LanguageDef :=
  module_language_view% SourceByteValues.ByteValues.language.toOption

theorem byteValues_loaded :
    SourceByteValues.ByteValues.language.toOption = some byteValues := by
  decide +kernel

/-- The relation signatures inferred for the queries of `byteValues`. -/
def byteValuesSignatures : List LogicRelationDecl :=
  []

theorem byteValues_signatures :
    SourceByteValues.ByteValues.relations.toOption = some byteValuesSignatures := by
  decide +kernel

/-- The canonical presentation of `byteValues`. -/
def byteValuesCanonical : LanguageDef :=
  module_language_view% (some byteValues.eraseBinderMetadata)

theorem byteValues_canonical : byteValues.eraseBinderMetadata = byteValuesCanonical := by decide_cbv

theorem byteValues_wellFormed : WellFormed byteValuesSignatures byteValues.eraseBinderMetadata := by
  rw [byteValues_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem byteValues_compilable : Compilable byteValues.eraseBinderMetadata := by
  rw [byteValues_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem byteValues_total (supply : List String) :
    ∃ rules, EquationRules.compile byteValues supply = .ok rules :=
  compile_total byteValues_wellFormed byteValues_compilable supply

namespace SourceHolPrefix
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteScalars.module"
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteValues.module"
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteDecode.module"
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteArithmetic.module"
#module_file "../../../../../../metta/gslt/module/readers/bytes/ByteRecords.module"
#module_file "../../../../../../metta/gslt/module/readers/hol/HOLRData.module"
#module_file "../../../../../../metta/gslt/module/readers/hol/HOLRPrefix.module"
end SourceHolPrefix

/-- `HOLRPrefix.module`, read from its module source. -/
def holPrefix : LanguageDef :=
  module_language_view% SourceHolPrefix.HOLRPrefix.language.toOption

theorem holPrefix_loaded :
    SourceHolPrefix.HOLRPrefix.language.toOption = some holPrefix := by
  decide +kernel

/-- The relation signatures inferred for the queries of `holPrefix`. -/
def holPrefixSignatures : List LogicRelationDecl :=
  []

theorem holPrefix_signatures :
    SourceHolPrefix.HOLRPrefix.relations.toOption = some holPrefixSignatures := by
  decide +kernel

/-- The canonical presentation of `holPrefix`. -/
def holPrefixCanonical : LanguageDef :=
  module_language_view% (some holPrefix.eraseBinderMetadata)

theorem holPrefix_canonical : holPrefix.eraseBinderMetadata = holPrefixCanonical := by decide_cbv

theorem holPrefix_wellFormed : WellFormed holPrefixSignatures holPrefix.eraseBinderMetadata := by
  rw [holPrefix_canonical]
  exact wellFormed_of_checks
    (valid_of_rows (by decide +kernel) (by decide +kernel) (by decide_cbv)) (by decide +kernel) (by decide +kernel)

theorem holPrefix_compilable : Compilable holPrefix.eraseBinderMetadata := by
  rw [holPrefix_canonical]
  exact compilable_of_checks (by decide +kernel) (by decide +kernel)

theorem holPrefix_total (supply : List String) :
    ∃ rules, EquationRules.compile holPrefix supply = .ok rules :=
  compile_total holPrefix_wellFormed holPrefix_compilable supply

/-! ## Not well-formed -/

namespace SourceMicromath
#module_file "../../../../../../metta/gslt/module/MicromathKernel.module"
end SourceMicromath

/-- `MicromathKernel.module`, read from its module source. -/
def micromath : LanguageDef :=
  module_language_view% SourceMicromath.MicromathKernel.language.toOption

theorem micromath_loaded :
    SourceMicromath.MicromathKernel.language.toOption = some micromath := by
  decide +kernel

/-- The canonical presentation of `micromath`. -/
def micromathCanonical : LanguageDef :=
  module_language_view% (some micromath.eraseBinderMetadata)

theorem micromath_canonical : micromath.eraseBinderMetadata = micromathCanonical := by decide_cbv

theorem micromath_not_wellFormed (signatures : List LogicRelationDecl) :
    ¬ WellFormed signatures micromath.eraseBinderMetadata :=
  not_wellFormed_of_refutes (by decide_cbv) signatures

/-- **The compiler reads `micromath`**: its rules are read by the capture convention, with canonical premises and no
freshness test. -/
theorem micromath_compilable : Compilable micromath.eraseBinderMetadata := by
  rw [micromath_canonical]
  exact compilable_of_checks (by decide_cbv) (by decide +kernel)

/-- **The compiler accepts `micromath`**, though it is well-formed against no signatures: the compiler does not read
the sorts of rules, and the correctness theorems, which ask well-formedness, do not reach it. -/
theorem micromath_compiles : ∃ rules, EquationRules.compile micromath [] = .ok rules := by
  have accepted : (EquationRules.clausesOf micromathCanonical []).isOk = true := by decide +kernel
  rw [EquationRules.compile_eq, micromath_canonical]
  cases computed : EquationRules.clausesOf micromathCanonical [] with
  | ok program => exact ⟨_, rfl⟩
  | error _ => rw [computed] at accepted; cases accepted

end Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus

#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.pi_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.ambientComm_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.ccsRec_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.petri_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.guardedPetri_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.quantifiedWorkflow_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.namedSets_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.fullLambda_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.datalogJoin_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.souffleGround_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.chrGround_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.pythonSemantics_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.erlangMailbox_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.erlangChannel_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.ocamlMachine_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.byteValues_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.holPrefix_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.micromath_not_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.micromath_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus.micromath_compiles
