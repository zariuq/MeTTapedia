module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.FurtherInferences
public import Mettapedia.Validation.Dedukti.KernelPage.Vectors
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.NecessaryPremises
public meta import Mettapedia.Validation.Dedukti.KernelPage
import all Init.Data.Repr

/-!
# A careless kernel

Two applications are the same if their functions and their arguments are. `DeduktiCarelessKernel.module` adds an
inference to Dedukti's kernel page that forgets the arguments.

* `CarelessKernel.accepted`: with it the page accepts `v`, a vector of the length `s z + s z`, at the length `s z`. The
  page itself does not (`Vectors.not_accepted`).
* `CarelessKernel.without_arguments`: it is an inference of the page without one of its premises. So it has no
  derivation in the logic (`NecessaryPremises.meetsApplication`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Dedukti.KernelPage

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open DeduktiComputationSource
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (Instances reconstructed derivesWith_closed)
open FamilyFormation.WrittenOut (T noSorts)
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace CarelessKernel

/-! ## The text -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../../metta/gslt/examples/DeduktiCarelessKernel.module" Careless
#joined_theory "../../../../../../metta/gslt/examples/DeduktiCarelessKernel.module" Shorter
end

#assembled_block Careless
#assembled_block Shorter

/-- The inference that forgets the arguments. -/
def forgetting : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Careless.block : Declarations K).rules.drop kernel.rules.length

/-- The kernel's page with this inference. -/
abbrev careless : Declarations K := withRules kernel (kernel.rules ++ forgetting)

theorem careless_eq : Careless.language = .ok ⟨families, careless⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Careless.module = .ok Careless.block) (by kernel_reflexivity)

/-- That a vector of the length `n` is accepted at the length `s z`. -/
def shorter : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Shorter.block : Declarations K).rules.drop careless.rules.length

theorem shorter_eq : Shorter.language = .ok ⟨families, withRules kernel (careless.rules ++ shorter)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Shorter.module = .ok Shorter.block) (by kernel_reflexivity)

/-- **The careless inference is the one of the page without the premise about the arguments.** -/
theorem without_arguments : (found (withRules kernel forgetting)).map (codeProved formers) =
    (found (withRules kernel [withoutPremise (page% "MeetsApplication") 1])).map (codeProved formers) := by
  kernel_reflexivity

/-! ## The derivation -/

/-- The careless inference in numbers. -/
def forgettingClause : InferenceCode :=
  evaluated% (((found (withRules kernel forgetting)).map (codeProved formers)).headD ⟨0, [], [], .idx 0⟩)

theorem forgettingClause_eq : (found (withRules kernel forgetting)).map (codeProved formers) = [forgettingClause] := by
  kernel_reflexivity

theorem forgetting_fits : fits (withRules kernel forgetting) = true := by kernel_reflexivity

theorem careless_fits : fits careless = true := fits_more kernel_fits forgetting_fits

/-- The inferences of the careless page as a table: those of the kernel's page and one more. -/
def carelessInferences : DefinitionCode :=
  ⟨table.formers, table.operations, DeduktiComputationSource.inferences ++ [forgettingClause],
    DeduktiComputationSource.inferences.length + 1⟩

theorem carelessInferences_eq : textTable formers (found careless) = carelessInferences :=
  (textTable_more (accepted_of_fits kernel_fits) (accepted_of_fits forgetting_fits) formers).trans
    ((congrArg₂ (fun old new => tableOf (provedNumbers formers kernel.constructors kernel.judgments) (old ++ new) [])
      inferences_eq forgettingClause_eq).trans (by kernel_reflexivity))

/-- The question in numbers. -/
def shorterClauses : List InferenceCode := evaluated% ((found (withRules careless shorter)).map (codeProved formers))

theorem shorterClauses_eq : (found (withRules careless shorter)).map (codeProved formers) = shorterClauses := by
  kernel_reflexivity

/-- The steps of the careless kernel: `vec n` and `vec (s z)` are the same, because `vec` is the same as `vec`. -/
def outline : Outline := Finding.by_ "ChecksOther" [Finding.constant 3,
  Finding.by_ "Same" [Finding.itself, Finding.itself, .inference kernel.rules.length [Finding.by_ "MeetsItself"]],
  Finding.by_ "SortedSeen" [Finding.applied (Finding.constant 2)
    (Finding.applied (Finding.constant 1) (Finding.constant 0))]]

/-- The derivation that this describes. -/
def answers : List CodedDerivations.Derivation := evaluated%
  (shorterClauses.map fun c => (outlined? carelessInferences ⟨kernel.judgments.length, kernel.rules.length + 1,
    kernel.rules.length + 1, kernel.rules.length + 1, [], [], []⟩ 40000 c outline).getD (.hypothesis 0))

theorem answers_pass : allDerived carelessInferences shorterClauses answers = true := by kernel_reflexivity

theorem shorter_fits : fits (withRules careless shorter) = true := by kernel_reflexivity

theorem shorter_answered : ∀ r ∈ found (withRules careless shorter),
    ∃ p, derivesClause (textTable formers (found careless)) (codeProved formers r) p = true :=
  lemmas_derived (k := careless) (is := shorter) (ks := found careless) (ls := found (withRules careless shorter))
    carelessInferences_eq shorterClauses_eq answers_pass

/-! ## What the careless kernel accepts -/

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))}
local notation "nat'" => (constant "nat" : T (names (V := Empty)) [] expr)

/-- What the file with vectors tells, the careless page may use. -/
theorem told_used {q : Query Judged (names (V := Empty))} (told : Tells Vectors.signature [] q) :
    AnswersWith careless C (Tells Vectors.signature) q :=
  ((Instances.holds_sup _ _ _).mp (derivesWith_closed (reconstructed careless) names C _).2).2 [] q told
    fun _ mem => (List.not_mem_nil mem).elim

theorem constant_told {c : String} {A : LF.Term} (found : Vectors.signature.constType c = some A) :
    AnswersWith careless C (Tells Vectors.signature) ⟨[], [], declares (constant c) (instanceAt noVariables A)⟩ :=
  told_used (.constant found [] noVariables)

/-- The length `s z + s z` on the page. -/
abbrev sum : T (names (V := Empty)) [] expr :=
  Vectors.plusAt noSorts (Vectors.succAt noSorts (constant "z")) (Vectors.succAt noSorts (constant "z"))

/-- The inference `Shorter` at the terms of the file. The terms are given for any sort arguments, and there are none. -/
theorem shorter_use (σ : Parameter (readAt shorter_fits ⟨0, by decide +kernel⟩).names → Ty K Empty)
    (terms : TermsFor (readAt shorter_fits ⟨0, by decide +kernel⟩) σ (names (V := Empty)) [])
    (asked : (Parameter [] → Ty K Empty) → J (names (V := Empty)) [])
    (premises : (Parameter [] → Ty K Empty) → List (Query Judged (names (V := Empty))))
    (asks : supply terms.assigned (unit names) (empty names)
      (strictAt σ (readAt shorter_fits ⟨0, by decide +kernel⟩).body.2) = asked supplied)
    (needs : (askedBy (readAt shorter_fits ⟨0, by decide +kernel⟩)).map (fun p =>
      request terms.assigned (unit names) (empty names) [] (strictUnder σ p)) = premises supplied)
    (given : ∀ q ∈ premises noSorts, AnswersWith careless C (Tells Vectors.signature) q) :
    AnswersWith careless C (Tells Vectors.signature) ⟨[], [], asked noSorts⟩ :=
  lemma_use careless_fits shorter_fits shorter_answered C (tells_stable _) ⟨0, by decide +kernel⟩ [] σ terms
    (asks.trans (congrArg asked supplied_eq)) (needs.trans (congrArg premises supplied_eq)) given

/-- **The careless kernel accepts `v` at the length `s z`.** -/
theorem accepted : AnswersWith careless C (Tells Vectors.signature)
    ⟨[], [], checks (constant "v") (expression [] (Vectors.vec (Vectors.succ Vectors.zero)))
      (expression [] (.con "v"))⟩ := by
  rw [expression_closed (.app .con (.app .con .con)) noVariables, expression_closed .con noVariables]
  exact kernel! shorter_use (C := C) plain
    (kernel! (nat', con "z", con "s", con "vec", con "v", sum, ()))
    (fun τ => checksAt τ (constant "v") (Vectors.vecAt τ (Vectors.succAt τ (constant "z"))) (constant "v"))
    (fun τ => [⟨[], [], declaresAt τ (constant "z") nat'⟩,
      ⟨[], [], declaresAt τ (constant "s") (PiAt τ nat' (constant "nat"))⟩,
      ⟨[], [], declaresAt τ (constant "vec") (PiAt τ nat' (sortAt τ (typeAt τ)))⟩,
      ⟨[], [], declaresAt τ (constant "v") (Vectors.vecAt τ sum)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_told (c := "z") (A := Vectors.nat) rfl)
      (forall_cons (constant_told (c := "s") (A := .pi Vectors.nat Vectors.nat) rfl)
        (forall_cons (constant_told (c := "vec") (A := .pi Vectors.nat (.srt .type)) rfl)
          (forall_cons (constant_told (c := "v")
            (A := Vectors.vec (Vectors.plus (Vectors.succ Vectors.zero) (Vectors.succ Vectors.zero))) rfl)
            forall_none))))

/-- **Dedukti's page does not**, whatever term it might answer with. -/
theorem not_accepted (t : T (names (V := Empty)) [] expr) : ¬ Answered C Vectors.signature
    ⟨[], [], checks t (expression [] (Vectors.vec (Vectors.succ Vectors.zero))) (expression [] (.con "v"))⟩ :=
  Vectors.not_accepted t
end
end CarelessKernel

end Mettapedia.Validation.Dedukti.KernelPage
