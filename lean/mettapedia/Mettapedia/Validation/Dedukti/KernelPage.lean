module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Files
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Lemmas
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Kernel
import all Init.Data.Repr

/-!
# What Dedukti's kernel page answers for two files

`DeduktiKernelFiles.module` states what the kernel is asked while it reads two small files. What a file declares are the
unknowns, and what the kernel is told of it are the premises. Each question has a derivation by the inferences of the
page, which the kernel of Lean checks (`questions_answered`).

So the page gives the answer for the terms of a file, where the file tells the premises (`answer`). `KernelPage.Levels`
and `KernelPage.Vectors` use this for the two files. Here are the types that both files have.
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
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule Interpretation commutes associates absorbs
  orthogonal_of_check normal_of_normalTest wellScoped_of_test confluent_of_orthogonal not_conv_of_normal)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (DerivesWith EqualityLaw Instances reconstructed derivesWith_closed)
open FamilyFormation.WrittenOut (T noSorts)
open ParametricDecode (Declarations)
open DeduktiLogicSource (declare)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The questions -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../metta/gslt/examples/DeduktiKernelFiles.module" Questions
end

#assembled_block Questions

/-- What the kernel is asked, as inferences. -/
def questions : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Questions.block : Declarations K).rules.drop kernel.rules.length

theorem questions_eq : Questions.language = .ok ⟨families, withRules kernel (kernel.rules ++ questions)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Questions.module = .ok Questions.block) (by kernel_reflexivity)

/-- Their names. -/
def questionNames : List String := evaluated% (questions.map (·.body.label))

/-! ## Their answers -/

/-- The inferences of the kernel's page as a table. -/
def kernelInferences : DefinitionCode := ⟨table.formers, table.operations, inferences, inferences.length⟩

theorem kernelInferences_eq : textTable formers (found kernel) = kernelInferences :=
  (congrArg (fun codes => tableOf (provedNumbers formers kernel.constructors kernel.judgments) codes [])
    inferences_eq).trans (by kernel_reflexivity)

/-- The questions in numbers. -/
def questionClauses : List InferenceCode := evaluated% ((found (withRules kernel questions)).map (codeProved formers))

theorem questionClauses_eq : (found (withRules kernel questions)).map (codeProved formers) = questionClauses := by
  kernel_reflexivity

namespace Finding
/-! Outlines of the derivations, one inference of the page after the other. Nothing is claimed about them. -/

/-- There are no laws of equality among the inferences of the page. -/
def guide : Search.Guide :=
  ⟨kernel.judgments.length, inferences.length, inferences.length, inferences.length, [], [], []⟩

/-- By the inference of the page with this name. -/
def by_ (name : String) (parts : List Outline := []) : Outline := .named kernel.rules name parts

/-- Something that is told, by its place among the premises of the question. -/
def told (n : Nat) (parts : List Outline := []) : Outline := .premise n parts

/-- A constant has its type. -/
def constant (n : Nat) : Outline := by_ "TypeDeclared" [told n]
/-- It is a type. -/
def known (n : Nat) : Outline := by_ "SortedSeen" [constant n]
def kind : Outline := by_ "SortedSeen" [by_ "TypeUniverse"]
def product (A B : Outline) : Outline := by_ "SortedSeen" [by_ "TypeProduct" [A, B]]
def applied (f a : Outline) : Outline := by_ "TypeApplication" [by_ "ProductSeen" [f], by_ "ChecksSeen" [a]]
def twice (f a b : Outline) : Outline := applied (applied f a) b

/-- The term is not changed. -/
def itself : Outline := by_ "HeadItself"
/-- Both terms are applications, and their functions are written in the same way. -/
def arguments (o : Outline) : Outline := by_ "MeetsApplication" [by_ "MeetsItself", o]
/-- The left term is rewritten first. -/
def rewritten (rule : Outline) (o : Outline) : Outline := by_ "Same" [by_ "HeadFires" [rule, itself], itself, o]
/-- A sum of two parts. -/
def parts : Outline := by_ "FlatSum" [itself, by_ "FlatPart", by_ "OntoPart"]

/-- `max a b` and `max b (max a zero)` are the same: `a` is the last part of the second sum, once the unit is left out,
and what is left is `b`. The premises with these numbers say that `max` is a sum and that `zero` is its unit. -/
def sums (ac unit : Nat) : Outline := by_ "MeetsSum" [told ac, parts, parts, by_ "EqualMore" [
  by_ "MinusPart" [by_ "TakenPart" [by_ "AmongLast" [told ac]], by_ "Same" [itself,
    by_ "HeadFires" [by_ "FiresLeft" [told unit, by_ "SameItself"], itself], by_ "MeetsItself"]],
  by_ "EqualPart" [by_ "SameItself"]]]

/-- `s z + s z` is `s (s z)`, by the second rule and the first one. -/
def computed : Outline := rewritten (told 2 [itself])
  (arguments (rewritten (told 1 [itself]) (by_ "MeetsItself")))

/-- `max x x` below `x : Level`, which is assumed. -/
def doubled : Outline := twice (constant 1) (by_ "TypeDeclared" [.hypothesis 0]) (by_ "TypeDeclared" [.hypothesis 0])

def outlines : List (String × Outline) := [
  ("TypeIsKind", kind), ("Known", known 0), ("Function", product (known 0) (known 0)),
  ("Operation", product (known 0) (product (known 0) (known 0))), ("Family", product (known 0) kind),
  ("Double", by_ "ChecksFunction" [itself, product (known 0) (known 0), known 0, known 0, by_ "ChecksSeen" [doubled]]),
  ("Greater", by_ "ChecksSeen" [twice (constant 0) (constant 1) (constant 2)]),
  ("Member", by_ "SortedSeen" [applied (constant 0) (constant 1)]),
  ("Statement", by_ "SortedSeen" [applied (constant 2)
    (twice (constant 1) (constant 4) (twice (constant 1) (constant 3) (constant 0)))]),
  ("Proof", by_ "ChecksOther" [constant 0,
    by_ "Same" [itself, itself, arguments (rewritten (told 1) (sums 2 3))], told 4]),
  ("Sums", by_ "Same" [itself, itself, sums 0 1]),
  ("Sum", by_ "SortedSeen" [applied (constant 3)
    (twice (constant 2) (applied (constant 1) (constant 0)) (applied (constant 1) (constant 0)))]),
  ("Two", by_ "SortedSeen" [applied (constant 2) (applied (constant 1) (applied (constant 1) (constant 0)))]),
  ("Computed", by_ "ChecksOther" [constant 0, by_ "Same" [itself, itself, arguments computed], told 3])]

def find (name : String) (c : InferenceCode) : Option CodedDerivations.Derivation :=
  (outlines.lookup name).bind (outlined? kernelInferences guide 40000 c)
end Finding

/-- For every question a derivation by the inferences of the page. -/
def answers : List CodedDerivations.Derivation := evaluated%
  ((questionNames.zip questionClauses).map fun (name, c) => (Finding.find name c).getD (.hypothesis 0))

theorem answers_pass : allDerived kernelInferences questionClauses answers = true := by kernel_reflexivity

theorem questions_fit : fits (withRules kernel questions) = true := by kernel_reflexivity

theorem questions_answered : ∀ r ∈ found (withRules kernel questions),
    ∃ p, derivesClause (textTable formers (found kernel)) (codeProved formers r) p = true :=
  lemmas_derived kernelInferences_eq questionClauses_eq answers_pass

/-! ## An answer at the terms of a file -/

/-- The variables of the empty context. There is none. -/
abbrev noVariables : Choice (V := Empty) [] := fun i => expression [] (.var i)

/-- The question with this name. -/
scoped macro "question% " name:str : term =>
  `((⟨evaluated% (questionNames.idxOf $name), by decide +kernel⟩ : Fin (withRules kernel questions).rules.length))

/-- A constant in no context. -/
abbrev con (c : String) : T (names (V := Empty)) [] expr := constant c

/-- There are no sort arguments. -/
scoped macro "plain" : term => `(kernel! (noSorts : Parameter [] → Ty K Empty))

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))} {Θ : Theory}

theorem forall_cons {α : Type} {P : α → Prop} {x : α} {xs : List α} (first : P x) (others : ∀ p ∈ xs, P p) :
    ∀ p ∈ x :: xs, P p := List.forall_mem_cons.mpr ⟨first, others⟩

theorem forall_none {α : Type} {P : α → Prop} : ∀ p ∈ ([] : List α), P p := fun _ mem => (List.not_mem_nil mem).elim

/-- What a file tells, the page may use. -/
theorem used {ps : List (Query Judged (names (V := Empty)))} {q : Query Judged (names (V := Empty))}
    (told : Tells Θ ps q) (given : ∀ p ∈ ps, Answered C Θ p) : Answered C Θ q :=
  ((Instances.holds_sup _ _ _).mp (derivesWith_closed (reconstructed kernel) names C _).2).2 ps q told given

/-- What is assumed, the page may use. -/
theorem assumed {Γ : List (Ty K Empty)} {hs : Facts Judged names Γ} {j : J names Γ} (mem : j ∈ hs) :
    Answered C Θ ⟨Γ, hs, j⟩ := fun _ closed _ => closed.hypothesis mem

theorem constant_used {c : String} {A : LF.Term} (found : Θ.constType c = some A) :
    Answered C Θ ⟨[], [], declares (constant c) (instanceAt noVariables A)⟩ :=
  used (.constant found [] noVariables) forall_none

/-- **An answer.** The question and its premises are given for any sort arguments of their operations, and there are
none. -/
theorem answer (i : Fin (withRules kernel questions).rules.length)
    (σ : Parameter (readAt questions_fit i).names → Ty K Empty)
    (terms : TermsFor (readAt questions_fit i) σ (names (V := Empty)) [])
    (asked : (Parameter [] → Ty K Empty) → J (names (V := Empty)) [])
    (premises : (Parameter [] → Ty K Empty) → List (Query Judged (names (V := Empty))))
    (asks : supply terms.assigned (unit names) (empty names) (strictAt σ (readAt questions_fit i).body.2) =
      asked supplied)
    (needs : (askedBy (readAt questions_fit i)).map (fun p =>
      request terms.assigned (unit names) (empty names) [] (strictUnder σ p)) = premises supplied)
    (given : ∀ q ∈ premises noSorts, Answered C Θ q) : Answered C Θ ⟨[], [], asked noSorts⟩ :=
  lemma_use kernel_fits questions_fit questions_answered C (tells_stable Θ) i [] σ terms
    (asks.trans (congrArg asked supplied_eq)) (needs.trans (congrArg premises supplied_eq)) given

/-- A closed term of the calculus, written out on the page. -/
abbrev writtenOut (t : LF.Term) : T (names (V := Empty)) [] expr := instanceAt noVariables t

/-- A type of a file in which nothing is left out is accepted if the page answers this about it. -/
theorem type_written {A : LF.Term} (closed : LF.WellScoped 0 A) (s : LF.Srt)
    (answered : Answered C Θ ⟨[], [], sorted (writtenOut A) (writtenOut A) (universeOf s)⟩) :
    AcceptedType C Θ (.full A) A :=
  ⟨Written.wellScoped_full closed, closed, s, by
    rw [expression_full, expression_closed closed noVariables]; exact answered⟩

/-- A term of a file is accepted if the page answers this about it and its type. -/
theorem term_answered {A t : LF.Term} {v : Written} (type : LF.WellScoped 0 A) (inScope : v.WellScoped 0)
    (closed : LF.WellScoped 0 t)
    (answered : Answered C Θ ⟨[], [], checks (v.instanceAt noVariables) (writtenOut A) (writtenOut t)⟩) :
    AcceptedTerm C Θ A v t :=
  ⟨inScope, closed, .inl (by
    rw [expression_closed type noVariables, expression_closed closed noVariables]; exact answered)⟩

/-- The same for a term in which nothing is left out. -/
theorem term_written {A t : LF.Term} (type : LF.WellScoped 0 A) (closed : LF.WellScoped 0 t)
    (answered : Answered C Θ ⟨[], [], checks (writtenOut t) (writtenOut A) (writtenOut t)⟩) :
    AcceptedTerm C Θ A (.full t) t :=
  term_answered type (Written.wellScoped_full closed) closed (by rw [instanceAt_full]; exact answered)

/-! ### Types that both files have -/

/-- `Type` is a kind. -/
theorem type_accepted : AcceptedType C Θ (.full (.srt .type)) (.srt .type) :=
  type_written .srt .kind (kernel! answer (C := C) (Θ := Θ) (question% "TypeIsKind") plain
    (kernel! ()) (fun τ => sortedAt τ (sortAt τ (typeAt τ)) (sortAt τ (typeAt τ)) (kindAt τ)) (fun _ => [])
    (by kernel_rfl) (by kernel_rfl) forall_none)

section
variable {c : String} (known : Θ.constType c = some (.srt .type))
include known

theorem known_accepted : AcceptedType C Θ (.full (.con c)) (.con c) :=
  type_written .con .type (kernel! answer (C := C) (Θ := Θ) (question% "Known") plain
    (kernel! (con c, ())) (fun τ => sortedAt τ (constant c) (constant c) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant c) (sortAt τ (typeAt τ))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used known) forall_none))

/-- `c -> c`. -/
theorem function_accepted : AcceptedType C Θ (.full (.pi (.con c) (.con c))) (.pi (.con c) (.con c)) :=
  type_written (.pi .con .con) .type (kernel! answer (C := C) (Θ := Θ)
    (question% "Function") plain (kernel! (con c, ()))
    (fun τ => sortedAt τ (PiAt τ (constant c) (constant c)) (PiAt τ (constant c) (constant c)) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant c) (sortAt τ (typeAt τ))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used known) forall_none))

/-- `c -> c -> c`. -/
theorem operation_accepted :
    AcceptedType C Θ (.full (.pi (.con c) (.pi (.con c) (.con c)))) (.pi (.con c) (.pi (.con c) (.con c))) :=
  type_written (.pi .con (.pi .con .con)) .type (kernel!
    answer (C := C) (Θ := Θ) (question% "Operation") plain (kernel! (con c, ()))
    (fun τ => sortedAt τ (PiAt τ (constant c) (PiAt τ (constant c) (constant c)))
      (PiAt τ (constant c) (PiAt τ (constant c) (constant c))) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant c) (sortAt τ (typeAt τ))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used known) forall_none))

/-- `c -> Type`. -/
theorem family_accepted : AcceptedType C Θ (.full (.pi (.con c) (.srt .type))) (.pi (.con c) (.srt .type)) :=
  type_written (.pi .con .srt) .kind (kernel! answer (C := C) (Θ := Θ)
    (question% "Family") plain (kernel! (con c, ()))
    (fun τ => sortedAt τ (PiAt τ (constant c) (sortAt τ (typeAt τ))) (PiAt τ (constant c) (sortAt τ (typeAt τ)))
      (kindAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant c) (sortAt τ (typeAt τ))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used known) forall_none))
end
end

end Mettapedia.Validation.Dedukti.KernelPage
