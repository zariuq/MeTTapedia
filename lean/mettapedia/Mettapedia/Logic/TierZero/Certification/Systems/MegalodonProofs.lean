module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.Logic.TierZero.Certification.Systems.Megalodon
public import Mettapedia.Languages.Megalodon.MathdataProofFormation
public import Mettapedia.Languages.Megalodon.SourceProofInvariant
public import Mettapedia.Languages.Megalodon.PublicationProofRefinement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Std.Data.String.ToNat

/-!
# Megalodon's language of proofs, from its definition

The module `MegalodonProofs` defines how Megalodon reads its proof terms. For each former of terms, one
clause answers `infer` with the type of the term, and for each former of proofs, one clause answers `prove`
with the theorem that the proof establishes, as expressions over operations on types, propositions and
contexts. Type variables, term variables and hypotheses are bound in the language itself. This file
connects the definition to Megalodon's verified checker and to its logic.

* **The verified checker is a host of the definition** (`host_satisfies`), in every environment and with
  every fuel for its normalization: reading `infer` as the type that the checker infers (`typeOf`), and each
  proof former as the step that `inferProof` makes for it, all nineteen clauses hold.
* **These steps are the checker's** (`question_proof`): the question about a proof term, asked at the
  readings of its immediate subproofs, has the value that the checker gives the whole proof.
* **The definition checks the proofs of the logic** (`checks`): the judgments obtained by asking its
  questions are exactly those that the rules derive (`obtained_iff`), and all of them are provable in
  Megalodon's own logic (`obtained_provable`).
* **The logic is typed** (`derivable_formed`): from hypotheses that are propositions of the context, and an
  environment that stores propositions, every derivable proposition is a proposition of its context.
* **The algorithm of Megalodon's reference implementation agrees** (`derivable_iff_reference`): as
  `PublicationProofRefinement` states it, with a substitution and a contraction of its own, it infers the same
  closed theorems from the proofs of this logic.
* **Its syntax writes every proof** (`writeProof`): a proof term is an expression in which each binder binds
  its variable, and asking the definition about the expression gives what the checker gives the proof term
  (`proof_written`, `derivable_iff_written`).
* **Running the clauses on a proof checks it.** From the question about any proof they reach an expression
  over the operations (`run_exists`). A runtime whose operations correspond to those of the host, and which
  gives the questions and the proof formers no meaning, reads from it the proposition that the checker
  infers, and nothing when the checker refuses (`runtime_run`). It is a kernel for the logic
  (`runtime_kernel`).

## The host

A value is read in a context, because a term under a binder has no index of its own. A bound variable is a
level, the number of variables of its kind bound outside it, and `Local`, `Hyp` and `TypeVar` turn the level
into Megalodon's index. A binder is the family of the instances of its body, and an operation that goes
under it takes the instance at the variable that the binder adds to the context. Types, terms and
hypotheses have scopes of their own, so a variable of one kind has no reading where another is asked for.

The proposition that a proof proves is in normal form here, because `inferProof` returns it so. Hence `Head`
leaves it as it is and conversion is equality, and the operations that build a proposition anew,
`Citation`, `Discharge` and `OpenTerm`, normalize it. Another host may keep propositions as they arise and
compute a head when it is asked for one. The relation by which to compare it with this host is "has this
normal form"; no such correspondence is proved here.

## Two side conditions

The checker applies a proof to any type, also to one with variables that the context does not have. In this
way it proves propositions that belong to no context. The definition asks that the type is a plain type of the
context (`Plain`), as Megalodon itself does where a term is applied to a type.

It asks also that a term which is applied to a type or abstracted over one has no free term variables
(`CheckClosed`). Then no computation carries a term below a type binder, and it does not matter whether the
substitution shifts the type variables of the term there. The checker's does (`Tm.instantiateAt`); a substitution
that does not would take a type variable of the term for the bound one. The terms that Megalodon's documents write
meet the condition (`document_terms_closed`).

So the logic that the definition checks (`Rule`) is Megalodon's with these two side conditions, and the
questions are the checker's steps after the same checks. The two logics agree on the proofs that meet the
conditions (`derives_iff_proposition`). `Controls.type_argument_separates` gives a proposition that only the wider
logic proves; it is not well formed. The other condition refuses proofs, as in `Controls.term_scope_refused`, where
the proposition has another proof that meets it.

Controls: the clauses run from the question about `λ p. λ h : p. h` to an expression over the operations,
whose value proves `∀ p, p → p`, also in a runtime that has the operations alone; a variable of another kind
and a hypothesis outside its scope prove nothing; and the clauses for implication and for type abstraction
without their conditions are not satisfied by the checker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Megalodon MathdataKernel ProofJudgment
open Mettapedia.Languages.Megalodon.BorrowedProofCursor (Judgment Rules)
open Mettapedia.Languages.Megalodon.SourceScopeInvariant (Scoped Protected)
open Mettapedia.Logic (Derives)
open ProofLanguage

section Source

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../../metta/gslt/module/MegalodonProofs.module"

end Source

namespace MegalodonProofs

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% MegalodonProofs.language.toOption

theorem definition_loaded : MegalodonProofs.language.toOption = some definition := by decide +kernel

/-! ## The host of readings in context -/

/-- The kinds of variables, each with a scope of its own. -/
inductive Kind where
  | type
  | term
  | hypothesis
  deriving DecidableEq

/-- A bound variable: its kind, and the number of variables of that kind bound outside it. -/
structure Variable where
  kind : Kind
  level : Nat

/-- The values of Megalodon's language of proofs. A type or a term is read in each context, and a proof or
a theorem is read as the proposition proved there. -/
inductive Value where
  | undefined
  | var (which : Variable)
  | literal (label : String)
  | type (read : Context → Option Tp)
  | term (read : Context → Option Tm)
  | proved (read : Context → Option Tm)
  | bound (body : Variable → Value)

namespace Value

/-- A literal is a name, -/
def name? : Value → Option Name
  | literal label => some label
  | _ => none

/-- and a numeral is also a number. -/
def index? : Value → Option Nat
  | literal label => label.toNat?
  | _ => none

def type? : Value → Context → Option Tp
  | type read, context => read context
  | _, _ => none

def term? : Value → Context → Option Tm
  | term read, context => read context
  | _, _ => none

def proved? : Value → Context → Option Tm
  | proved read, context => read context
  | _, _ => none

/-- The body of a binder at a variable. -/
def opened : Value → Variable → Value
  | bound body, given => body given
  | _, _ => undefined

/-- The level of a variable of the given kind. -/
def level? (kind : Kind) : Value → Option Nat
  | var which => if which.kind = kind then some which.level else none
  | _ => none

/-- A proof or a theorem states what it is read as proving, in each context. -/
def states (value : Value) (judgment : Judgment) : Prop :=
  value.proved? judgment.context = some judgment.proposition

@[simp] theorem type?_type (read : Context → Option Tp) (context : Context) :
    (type read).type? context = read context := rfl

@[simp] theorem term?_term (read : Context → Option Tm) (context : Context) :
    (term read).term? context = read context := rfl

@[simp] theorem proved?_proved (read : Context → Option Tm) (context : Context) :
    (proved read).proved? context = read context := rfl

@[simp] theorem proved?_type (read : Context → Option Tp) (context : Context) :
    (type read).proved? context = none := rfl

/-! Variables, literals, types and terms state nothing. -/

@[simp] theorem var_states (which : Variable) (judgment : Judgment) : ¬ (var which).states judgment := nofun

@[simp] theorem literal_states (label : String) (judgment : Judgment) : ¬ (literal label).states judgment := nofun

@[simp] theorem type_states (read : Context → Option Tp) (judgment : Judgment) :
    ¬ (type read).states judgment := nofun

@[simp] theorem term_states (read : Context → Option Tm) (judgment : Judgment) :
    ¬ (term read).states judgment := nofun

@[simp] theorem opened_bound (body : Variable → Value) (which : Variable) :
    (bound body).opened which = body which := rfl

end Value

/-- The index of the variable at a level: the number of variables bound inside it. -/
def indexOf (size level : Nat) : Option Nat := if level < size then some (size - 1 - level) else none

/-- The level of the variable that an index finds in a scope. An index outside the scope finds none, and
has a level outside it. -/
def levelOf (size index : Nat) : Nat := if index < size then size - 1 - index else size

theorem indexOf_levelOf (size index : Nat) :
    indexOf size (levelOf size index) = if index < size then some index else none := by
  unfold levelOf indexOf
  by_cases inside : index < size
  · simp only [inside, show size - 1 - index < size by omega, ↓reduceIte, Option.some.injEq]
    omega
  · simp [inside]

/-- The context inside a type binder: the same entries, moved under a further type variable. -/
def underType (context : Context) : Context :=
  ⟨context.typeDepth + 1, context.terms.map (Tp.shift 0 1), context.hypotheses.map (Tm.typeShift 0 1)⟩

/-- The number of variables of each kind in a context. -/
def size (context : Context) : Kind → Nat
  | .type => context.typeDepth
  | .term => context.terms.length
  | .hypothesis => context.hypotheses.length

/-- The variable that a binder of the given kind adds to a context. -/
def fresh (kind : Kind) (context : Context) : Variable := ⟨kind, size context kind⟩

/-- Megalodon's index of a bound variable among those of its kind in a context. -/
def Value.index (kind : Kind) (x : Value) (context : Context) : Option Nat := do
  indexOf (size context kind) (← x.level? kind)

/-! The parts of a type and of a proposition, where it has them. -/

def domain? : Tp → Option Tp
  | .arr a _ => some a
  | _ => none

def range? : Tp → Option Tp
  | .arr _ b => some b
  | _ => none

/-- The type over which a universal proposition quantifies. -/
def quantified? : Tm → Option Tp
  | .all a _ => some a
  | _ => none

def antecedent? : Tm → Option Tm
  | .imp p _ => some p
  | _ => none

def consequent? : Tm → Option Tm
  | .imp _ q => some q
  | _ => none

/-- **The type of a term in a context**: the one that the checker infers, for a term in which no term variable is
free below a type application or a type binder. -/
def typeOf (environment : Environment) (Γ : Context) (t : Tm) : Option Tp :=
  if Protected t then inferTerm environment Γ.typeDepth Γ.terms t else none

theorem typeOf_eq_some {environment : Environment} {Γ : Context} {t : Tm} {a : Tp} :
    typeOf environment Γ t = some a ↔ Protected t ∧ inferTerm environment Γ.typeDepth Γ.terms t = some a := by
  simp [typeOf]

section Operations

open Value

variable (environment : Environment) (fuel : Nat)

/-- The proposition that a proof proves in each context, as the checker infers it. -/
def infers (proof : Pf) (Γ : Context) : Option Tm :=
  inferProof environment fuel Γ.typeDepth Γ.terms Γ.hypotheses proof

/-- The constants of the definition; every other atom is a literal. -/
def nullary (name : String) : Value :=
  match name with
  | "Prop" => .type fun _ => some .prop
  | "PrefixOnly" => .type fun _ => none
  | label => .literal label

def unary (name : String) (x : Value) : Value :=
  match name with
  -- Types
  | "TypeVar" => .type fun Γ => do return .var (← x.index .type Γ)
  | "Base" => .type fun _ => do return .base (← x.index?)
  | "Polymorphic" => .type fun Γ => do return .all (← (x.opened (fresh .type Γ)).type? (underType Γ))
  -- Terms
  | "Local" => .term fun Γ => do return .db (← x.index .term Γ)
  | "Named" => .term fun _ => do return .named (← x.name?)
  | "Primitive" => .term fun _ => do return .prim (← x.index?)
  | "TypeLam" => .term fun Γ => do return .typeLam (← (x.opened (fresh .type Γ)).term? (underType Γ))
  | "TypeAll" => .term fun Γ => do return .typeAll (← (x.opened (fresh .type Γ)).term? (underType Γ))
  -- The checker's steps
  | "infer" => .type fun Γ => do typeOf environment Γ (← x.term? Γ)
  | "Hyp" => .proved fun Γ => do infers environment fuel (.hyp (← x.index .hypothesis Γ)) Γ
  | "Known" => .proved fun Γ => do infers environment fuel (.known (← x.name?)) Γ
  | "Hole" => .proved fun Γ => do infers environment fuel (.gpa (← x.name?)) Γ
  | "ProofTypeLam" => .proved fun Γ =>
      if Γ.terms.isEmpty && Γ.hypotheses.isEmpty then
        return .typeAll (← (x.opened (fresh .type Γ)).proved? Γ.typeBinder)
      else none
  | "prove" => .proved fun Γ => x.proved? Γ
  -- The operations
  | "Lookup" => .type fun Γ => do Γ.terms.reverse[← x.level? .term]?
  | "Declared" => .type fun _ => do return (← environment.lookupTerm? (← x.name?)).type
  | "BuiltinType" => .type fun _ => do environment.primitives[← x.index?]?
  | "Plain" => .type fun Γ => do
      let a ← x.type? Γ
      if a.plainWellFormed Γ.typeDepth then some a else none
  | "Domain" => .type fun Γ => do domain? (← x.type? Γ)
  | "Range" => .type fun Γ => do range? (← x.type? Γ)
  | "Head" => .proved fun Γ => x.proved? Γ
  | "DomainOf" => .type fun Γ => do quantified? (← x.proved? Γ)
  | "Antecedent" => .term fun Γ => do antecedent? (← x.proved? Γ)
  | "Consequent" => .proved fun Γ => do consequent? (← x.proved? Γ)
  | "Assumption" => .proved fun Γ => do Γ.hypotheses.reverse[← x.level? .hypothesis]?
  | "Citation" => .proved fun _ => do normalize environment fuel (← environment.lookupKnown? (← x.name?))
  | "MissingProof" => .proved fun _ => none
  | "GeneralizeType" => .proved fun Γ => do
      return .typeAll (← (x.opened (fresh .type Γ)).proved? (underType Γ))
  | "ClosedContext" => .proved fun Γ =>
      if Γ.terms = [] ∧ Γ.hypotheses = [] then x.proved? Γ else none
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  -- Types
  | "Arrow" => .type fun Γ => do return .arr (← x.type? Γ) (← y.type? Γ)
  -- Terms
  | "App" => .term fun Γ => do return .app (← x.term? Γ) (← y.term? Γ)
  | "Imp" => .term fun Γ => do return .imp (← x.term? Γ) (← y.term? Γ)
  | "TypeApp" => .term fun Γ => do return .typeApp (← x.term? Γ) (← y.type? Γ)
  | "Lam" => .term fun Γ => do
      let a ← x.type? Γ
      return .lam a (← (y.opened (fresh .term Γ)).term? (Γ.termBinder a))
  | "All" => .term fun Γ => do
      let a ← x.type? Γ
      return .all a (← (y.opened (fresh .term Γ)).term? (Γ.termBinder a))
  -- The checker's steps
  | "TermApp" => .proved fun Γ => do
      let .all domain body ← x.proved? Γ | none
      let argument ← y.term? Γ
      let actual ← typeOf environment Γ argument
      if actual != domain then none else
      let normalizedArgument ← deltaNormalize environment fuel argument
      normalize environment fuel (Tm.instantiate normalizedArgument body)
  | "ProofApp" => .proved fun Γ => do
      let .imp domain codomain ← x.proved? Γ | none
      let actual ← y.proved? Γ
      if actual = domain then some codomain else none
  | "ProofLam" => .proved fun Γ => do
      let proposition ← x.term? Γ
      if (← typeOf environment Γ proposition) != .prop then none
      let normalized ← normalize environment fuel proposition
      return .imp normalized (← (y.opened (fresh .hypothesis Γ)).proved? (Γ.proofBinder normalized))
  | "TermLam" => .proved fun Γ => do
      let a ← x.type? Γ
      if !a.plainWellFormed Γ.typeDepth then none else
      return .all a (← (y.opened (fresh .term Γ)).proved? (Γ.termBinder a))
  | "ProofTypeApp" => .proved fun Γ => do
      let a ← y.type? Γ
      if !a.plainWellFormed Γ.typeDepth then none else
      let .typeAll body ← x.proved? Γ | none
      some (Tm.typeInstantiate a body)
  -- The operations
  | "Specialize" => .type fun Γ => do
      let .all body ← y.type? Γ | none
      return Tp.instantiate (← x.type? Γ) body
  | "UnderTerm" => .type fun Γ => do (y.opened (fresh .term Γ)).type? (Γ.termBinder (← x.type? Γ))
  | "CheckClosed" => .type fun Γ => do if Scoped 0 (← x.term? Γ) then y.type? Γ else none
  | "OpenTerm" => .proved fun Γ => do
      let .all _ body ← x.proved? Γ | none
      normalize environment fuel (Tm.instantiate (← deltaNormalize environment fuel (← y.term? Γ)) body)
  | "OpenType" => .proved fun Γ => do
      let .typeAll body ← y.proved? Γ | none
      return Tm.typeInstantiate (← x.type? Γ) body
  | "Discharge" => .proved fun Γ => do
      let p ← normalize environment fuel (← x.term? Γ)
      return .imp p (← (y.opened (fresh .hypothesis Γ)).proved? (Γ.proofBinder p))
  | "Generalize" => .proved fun Γ => do
      let a ← x.type? Γ
      return .all a (← (y.opened (fresh .term Γ)).proved? (Γ.termBinder a))
  | _ => .undefined

def ternary (name : String) (x y z : Value) : Value :=
  match name with
  | "Expect" => .type fun Γ => do
      let expected ← x.type? Γ
      let actual ← y.type? Γ
      if actual = expected then z.type? Γ else none
  | "CheckType" => .proved fun Γ => do
      let expected ← x.type? Γ
      let actual ← y.type? Γ
      if actual = expected then z.proved? Γ else none
  | "CheckConversion" => .proved fun Γ => do
      let actual ← x.proved? Γ
      let expected ← y.term? Γ
      if actual = expected then z.proved? Γ else none
  | _ => .undefined

def operation (name : String) : List Value → Value
  | [] => nullary name
  | [x] => unary environment fuel name x
  | [x, y] => binary environment fuel name x y
  | [x, y, z] => ternary name x y z
  | _ => .undefined

/-- **The host of readings in context**: `infer` is Megalodon's verified type inference, on the terms whose
polymorphic parts are closed, and the proof formers are the steps of its verified proof checker. -/
def host : FiniteModel Value where
  junk := .undefined
  lam body := .bound fun given => body (.var given)
  operation := operation environment fuel

end Operations

/-! ## Every clause holds -/

/-- Each clause applies its operands to the binders around them. -/
theorem aligned_clause {clause : RewriteRule} (member : clause ∈ definition.rewrites) : aligned clause = true :=
  List.all_eq_true.mp (show definition.rewrites.all aligned = true by decide +kernel) clause member

/-- An operand that a clause introduces under one binder is read at the value bound there. -/
theorem outer_bound (clause : RewriteRule) (operands : Valuation Value) {name : String}
    (depth : depths clause name = 1) (x : Value) :
    outerValuation (depths clause) operands name [x] = operands name [x] :=
  outerValuation_of_le (by simp [depth]) operands

/-- The entry that the variable at a level added to a scope is found at the variable's index. -/
theorem reverse_get {α : Type} (entries : List α) (level : Nat) :
    entries.reverse[level]? = (indexOf entries.length level).bind (entries[·]?) := by
  unfold indexOf
  split
  · rename_i inside
    simp [List.getElem?_reverse inside]
  · rename_i outside
    simp [Nat.le_of_not_lt outside]

theorem underType_closed {context : Context} (terms : context.terms = []) (hypotheses : context.hypotheses = []) :
    underType context = context.typeBinder := by
  simp [underType, Context.typeBinder, terms, hypotheses]

section Clauses

open Value

/-- **The verified checker satisfies the definition.** -/
theorem host_satisfies (environment : Environment) (fuel : Nat) :
    Satisfies (host environment fuel) definition := by
  intro clause member operands
  rw [question_of_aligned (aligned_clause member), answer_of_aligned (aligned_clause member)]
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (decide := true) only [eval, evalList, outerValuation_nil, outer_bound, host, operation, nullary, unary,
      binary, ternary, type?_type, term?_term, proved?_proved, opened_bound, Option.pure_def, Option.bind_eq_bind,
      Value.type.injEq, Value.proved.injEq]
  all_goals funext Γ
  -- VariableType
  · cases level : (operands "x" []).level? .term with
    | none => simp [Value.index, level]
    | some level => simp [Value.index, level, size, reverse_get, typeOf, Protected, inferTerm, Option.bind_assoc]
  -- DeclaredType
  · cases (operands "h" []).name? with
    | none => rfl
    | some h => cases found : environment.lookupTerm? h <;> simp [typeOf, Protected, inferTerm, found]
  -- PrimitiveType
  · cases (operands "i" []).index? <;> simp [typeOf, Protected, inferTerm]
  -- Application
  · cases (operands "f" []).term? Γ with
    | none => rfl
    | some f =>
      cases (operands "x" []).term? Γ with
      | none => simp
      | some x =>
        by_cases one : Protected f <;> by_cases two : Protected x <;> simp only [typeOf, Protected, one, two,
          and_true, and_false, ↓reduceIte, Option.bind_some, Option.bind_none, Option.bind_fun_none]
        cases function : inferTerm environment Γ.typeDepth Γ.terms f with
        | none => simp [inferTerm, function]
        | some type =>
          cases type <;> cases argument : inferTerm environment Γ.typeDepth Γ.terms x <;>
            simp [inferTerm, function, argument, domain?, range?]
  -- Abstraction
  · cases (operands "a" []).type? Γ with
    | none => rfl
    | some a =>
      cases formed : a.plainWellFormed Γ.typeDepth <;> simp only [formed, Option.bind_some, ↓reduceIte] <;>
        cases (operands "b" [var (fresh .term Γ)]).term? (Γ.termBinder a) with
        | none => simp
        | some b =>
          by_cases safe : Protected b <;> simp [typeOf, Protected, safe, inferTerm, formed, Context.termBinder]
  -- Implication
  · cases (operands "p" []).term? Γ with
    | none => rfl
    | some p =>
      cases (operands "q" []).term? Γ with
      | none => simp
      | some q =>
        by_cases safe : Protected p <;> by_cases safe' : Protected q <;>
          cases one : inferTerm environment Γ.typeDepth Γ.terms p <;>
          cases two : inferTerm environment Γ.typeDepth Γ.terms q <;>
          simp [typeOf, Protected, safe, safe', inferTerm, one, two]
  -- Universal
  · cases (operands "a" []).type? Γ with
    | none => rfl
    | some a =>
      cases formed : a.plainWellFormed Γ.typeDepth <;> simp only [formed, Option.bind_some, ↓reduceIte] <;>
        cases (operands "b" [var (fresh .term Γ)]).term? (Γ.termBinder a) with
        | none => simp
        | some b =>
          by_cases safe : Protected b <;> simp [typeOf, Protected, safe, inferTerm, formed, Context.termBinder]
  -- TypeApplication
  · cases (operands "f" []).term? Γ with
    | none => rfl
    | some f =>
      by_cases closed : Scoped 0 f <;> by_cases safe : Protected f <;> cases (operands "a" []).type? Γ with
      | none =>
        cases typed : typeOf environment Γ f with
        | none => simp [typed]
        | some type => cases type <;> simp [closed, typed]
      | some a =>
        cases formed : a.plainWellFormed Γ.typeDepth <;>
          cases function : inferTerm environment Γ.typeDepth Γ.terms f with
          | none => simp [typeOf, Protected, closed, safe, inferTerm, function, formed]
          | some type => cases type <;> simp [typeOf, Protected, closed, safe, inferTerm, function, formed]
  -- TypeAbstraction
  · cases (operands "b" [var (fresh .type Γ)]).term? (underType Γ) with
    | none => rfl
    | some b =>
      by_cases closed : Scoped 0 b <;> by_cases safe : Protected b <;>
        simp [typeOf, Protected, closed, safe, inferTerm, underType]
  -- TypePrefix
  · cases (operands "b" [var (fresh .type Γ)]).term? (underType Γ) <;> simp [typeOf, inferTerm]
  -- Hypothesis
  · cases level : (operands "x" []).level? .hypothesis with
    | none => simp [Value.index, level]
    | some level => simp [Value.index, level, size, reverse_get, infers, inferProof]
  -- Cite
  · cases (operands "h" []).name? <;> simp [infers, inferProof]
  -- Incomplete
  · cases (operands "h" []).name? <;> rfl
  -- EliminateTerm
  · cases (operands "p" []).proved? Γ with
    | none => rfl
    | some p =>
      cases (operands "x" []).term? Γ with
      | none => cases p <;> simp [quantified?]
      | some x =>
        cases p <;> cases argument : typeOf environment Γ x <;> simp [argument, quantified?]
  -- EliminateImplication
  · cases (operands "p" []).proved? Γ with
    | none => cases (operands "q" []).proved? Γ <;> simp
    | some p =>
      cases (operands "q" []).proved? Γ <;> cases p <;> simp [antecedent?, consequent?]
  -- IntroduceImplication
  · cases (operands "t" []).term? Γ with
    | none => rfl
    | some t =>
      cases typed : typeOf environment Γ t <;> simp [typed]
  -- IntroduceTerm
  · cases (operands "a" []).type? Γ with
    | none => rfl
    | some a => cases formed : a.plainWellFormed Γ.typeDepth <;> simp [formed]
  -- EliminateType
  · cases (operands "a" []).type? Γ with
    | none =>
      cases (operands "p" []).proved? Γ with
      | none => rfl
      | some p => cases p <;> rfl
    | some a =>
      cases formed : a.plainWellFormed Γ.typeDepth <;>
        cases (operands "p" []).proved? Γ with
        | none => simp [formed]
        | some p => cases p <;> simp [formed]
  -- IntroduceType
  · by_cases closed : Γ.terms = [] ∧ Γ.hypotheses = []
    · simp [closed, underType_closed closed.1 closed.2]
    · simp [closed]

end Clauses

/-! ## The logic -/

/-- **Megalodon's rules with two side conditions.** They are the rules of its proof constructors
(`BorrowedProofCursor.Rules`). A type argument is a plain type of the context, and the terms that a proof mentions
have a type in the sense of `typeOf`. -/
inductive Rule (environment : Environment) (fuel : Nat) : List Judgment → Judgment → Prop where
  | hyp {Γ : Context} {index : Nat} {p : Tm} :
      Γ.hypotheses[index]? = some p → Rule environment fuel [] ⟨Γ, p⟩
  | known {Γ : Context} {name : Name} {source p : Tm} :
      environment.lookupKnown? name = some source → normalize environment fuel source = some p →
      Rule environment fuel [] ⟨Γ, p⟩
  | termApp {Γ : Context} {argument unfolded body p : Tm} {a : Tp} :
      typeOf environment Γ argument = some a →
      deltaNormalize environment fuel argument = some unfolded →
      normalize environment fuel (Tm.instantiate unfolded body) = some p →
      Rule environment fuel [⟨Γ, .all a body⟩] ⟨Γ, p⟩
  | proofApp {Γ : Context} {p q : Tm} : Rule environment fuel [⟨Γ, .imp p q⟩, ⟨Γ, p⟩] ⟨Γ, q⟩
  | termLam {Γ : Context} {a : Tp} {body : Tm} :
      a.plainWellFormed Γ.typeDepth = true →
      Rule environment fuel [⟨Γ.termBinder a, body⟩] ⟨Γ, .all a body⟩
  | proofLam {Γ : Context} {source p q : Tm} :
      typeOf environment Γ source = some .prop →
      normalize environment fuel source = some p →
      Rule environment fuel [⟨Γ.proofBinder p, q⟩] ⟨Γ, .imp p q⟩
  | typeApp {Γ : Context} {a : Tp} {body : Tm} :
      a.plainWellFormed Γ.typeDepth = true →
      Rule environment fuel [⟨Γ, .typeAll body⟩] ⟨Γ, Tm.typeInstantiate a body⟩
  | typeLam {Γ : Context} {body : Tm} :
      Γ.terms = [] → Γ.hypotheses = [] →
      Rule environment fuel [⟨Γ.typeBinder, body⟩] ⟨Γ, .typeAll body⟩

/-- Each is a rule of Megalodon's checker. -/
theorem Rule.source {environment : Environment} {fuel : Nat} {premises : List Judgment} {judgment : Judgment}
    (rule : Rule environment fuel premises judgment) : Rules environment fuel premises judgment := by
  cases rule with
  | hyp found => exact .hyp found
  | known found normal => exact .known found normal
  | termApp typed unfolded normal => exact .termApp (typeOf_eq_some.mp typed).2 unfolded normal
  | proofApp => exact .proofApp
  | termLam formed => exact .termLam formed
  | proofLam typed normal => exact .proofLam (typeOf_eq_some.mp typed).2 normal
  | typeApp _ => exact .typeApp
  | typeLam terms hypotheses => exact .typeLam terms hypotheses

/-- The side conditions on the terms and types in a proof: in its terms no term variable is free below a type
application or a type binder, and its type arguments are plain types of the scope where they stand. -/
def sideConditions (typeDepth : Nat) : Pf → Bool
  | .gpa _ | .hyp _ | .known _ => true
  | .termApp p t | .proofLam t p => decide (Protected t) && sideConditions typeDepth p
  | .termLam _ p => sideConditions typeDepth p
  | .proofApp p q => sideConditions typeDepth p && sideConditions typeDepth q
  | .typeApp p a => a.plainWellFormed typeDepth && sideConditions typeDepth p
  | .typeLam p => sideConditions (typeDepth + 1) p

/-- In the terms that a document writes, a type is applied to a declared name only. So they meet the condition. -/
theorem document_terms_closed {t : Tm} (written : SourceTermFragment.Term t) : Protected t := by
  have closed : ∀ {head : Tm}, SourceTermFragment.Head head → Scoped 0 head ∧ Protected head := fun head => by
    induction head with
    | named | prim => exact ⟨trivial, trivial⟩
    | typeApp _ _ ih => exact ⟨ih.1, ih⟩
  induction written with
  | db => trivial
  | head head => exact (closed head).2
  | app _ _ one two | imp _ _ one two => exact ⟨one, two⟩
  | lam _ _ ih | all _ _ ih => exact ih

/-- What a proof proves in a context: the proposition that the checker infers, for a proof that meets the side
conditions. -/
def proposition? (environment : Environment) (fuel : Nat) (proof : Pf) (Γ : Context) : Option Tm :=
  if sideConditions Γ.typeDepth proof then infers environment fuel proof Γ else none

section Logic

variable {environment : Environment} {fuel : Nat}

/-- **These rules prove what the checker infers from proofs that meet the side conditions.** -/
theorem derives_iff_proposition (judgment : Judgment) :
    Derives (Rule environment fuel) judgment ↔
      ∃ proof, proposition? environment fuel proof judgment.context = some judgment.proposition := by
  constructor
  · intro derivation
    suffices proved : ∃ proof, sideConditions judgment.context.typeDepth proof = true ∧
        ProofJudgment.Proves environment fuel judgment.context proof judgment.proposition by
      obtain ⟨proof, formed, proves⟩ := proved
      exact ⟨proof, by simpa [proposition?, formed, infers] using proves.infer⟩
    refine derivation.least (fun judgment => ∃ proof,
      sideConditions judgment.context.typeDepth proof = true ∧
        ProofJudgment.Proves environment fuel judgment.context proof judgment.proposition) ?_
    intro premises judgment rule ih
    cases rule with
    | hyp found => exact ⟨_, rfl, .hyp found⟩
    | known found normal => exact ⟨_, rfl, .known found normal⟩
    | termApp typed unfolded normal =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      obtain ⟨safe, typed⟩ := typeOf_eq_some.mp typed
      exact ⟨.termApp p _, by simp [sideConditions, safe, formed], .termApp proves typed unfolded normal⟩
    | proofApp =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      obtain ⟨q, formed', proves'⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨.proofApp p q, by simpa [sideConditions] using ⟨formed, formed'⟩, .proofApp proves proves'⟩
    | termLam plain =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      exact ⟨.termLam _ p, formed, .termLam plain proves⟩
    | proofLam typed normal =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      obtain ⟨safe, typed⟩ := typeOf_eq_some.mp typed
      exact ⟨.proofLam _ p, by simpa [sideConditions, safe, Context.proofBinder] using formed,
        .proofLam typed normal proves⟩
    | typeApp plain =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      exact ⟨.typeApp p _, by simpa [sideConditions] using ⟨plain, formed⟩, .typeApp proves⟩
    | typeLam terms hypotheses =>
      obtain ⟨p, formed, proves⟩ := ih _ List.mem_cons_self
      exact ⟨.typeLam p, formed, .typeLam terms hypotheses proves⟩
  · rintro ⟨proof, inferred⟩
    obtain ⟨formed, proves⟩ : sideConditions judgment.context.typeDepth proof = true ∧
        ProofJudgment.Proves environment fuel judgment.context proof judgment.proposition := by
      simp only [proposition?, Option.ite_none_right_eq_some] at inferred
      exact ⟨inferred.1, proves_of_infer inferred.2⟩
    obtain ⟨Γ, p⟩ := judgment
    clear inferred
    simp only at formed proves
    have only : ∀ {J : Judgment}, Derives (Rule environment fuel) J →
        ∀ premise ∈ [J], Derives (Rule environment fuel) premise :=
      fun derived premise member => List.mem_singleton.mp member ▸ derived
    induction proves with
    | hyp found => exact .node [] _ (.hyp found) (by simp)
    | known found normal => exact .node [] _ (.known found normal) (by simp)
    | termApp _ typed unfolded normal ih =>
      simp only [sideConditions, Bool.and_eq_true, decide_eq_true_eq] at formed
      exact .node _ _ (.termApp (typeOf_eq_some.mpr ⟨formed.1, typed⟩) unfolded normal) (only (ih formed.2))
    | @proofApp Γ _ _ p q _ _ first second =>
      simp only [sideConditions, Bool.and_eq_true] at formed
      refine .node _ _ (.proofApp (p := p)) fun premise member => ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact first formed.1
      · exact only (second formed.2) premise member
    | termLam plain _ ih => exact .node _ _ (.termLam plain) (only (ih formed))
    | proofLam typed normal _ ih =>
      simp only [sideConditions, Bool.and_eq_true, decide_eq_true_eq] at formed
      exact .node _ _ (.proofLam (typeOf_eq_some.mpr ⟨formed.1, typed⟩) normal) (only (ih formed.2))
    | typeApp _ ih =>
      simp only [sideConditions, Bool.and_eq_true] at formed
      exact .node _ _ (.typeApp formed.1) (only (ih formed.2))
    | typeLam terms hypotheses _ ih => exact .node _ _ (.typeLam terms hypotheses) (only (ih formed))

/-! ## The questions are the instances of the rules, and the checker's steps -/

open Value

/-- **An answer is the conclusion of a rule**, whose premises the operands state. -/
theorem question_rule {clause : RewriteRule} (member : clause ∈ definition.rewrites)
    (operands : Valuation Value) {judgment : Judgment}
    (answered : (question (host environment fuel) clause operands).states judgment) :
    ∃ premises, Rule environment fuel premises judgment ∧
      ∀ premise ∈ premises, ∃ name env, (operands name env).states premise := by
  obtain ⟨Γ, p⟩ := judgment
  have only : ∀ {J : Judgment} (name : String) (env : List Value), (operands name env).states J →
      ∀ premise ∈ [J], ∃ name env, (operands name env).states premise :=
    fun name env stated premise member => ⟨name, env, List.mem_singleton.mp member ▸ stated⟩
  rw [question_of_aligned (aligned_clause member)] at answered
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (decide := true) only [states, eval, evalList, outerValuation_nil, outer_bound, host, operation, unary,
      binary, term?_term, proved?_proved, proved?_type, opened_bound, Option.pure_def, Option.bind_eq_bind,
      reduceCtorEq] at answered
  -- Hypothesis
  · obtain ⟨index, -, found⟩ := Option.bind_eq_some_iff.mp answered
    exact ⟨[], .hyp (by simpa [infers, inferProof] using found), by simp⟩
  -- Cite
  · obtain ⟨h, -, answered⟩ := Option.bind_eq_some_iff.mp answered
    simp only [infers, inferProof, Option.bind_eq_bind] at answered
    obtain ⟨source, found, normal⟩ := Option.bind_eq_some_iff.mp answered
    exact ⟨[], .known found normal, by simp⟩
  -- Incomplete
  · obtain ⟨h, -, answered⟩ := Option.bind_eq_some_iff.mp answered
    simp [infers, inferProof] at answered
  -- EliminateTerm
  · obtain ⟨function, stated, answered⟩ := Option.bind_eq_some_iff.mp answered
    cases function with
    | all a body =>
      obtain ⟨argument, -, answered⟩ := Option.bind_eq_some_iff.mp answered
      obtain ⟨actual, typed, answered⟩ := Option.bind_eq_some_iff.mp answered
      by_cases same : actual = a
      · subst same
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at answered
        obtain ⟨unfolded, unfolds, normal⟩ := Option.bind_eq_some_iff.mp answered
        exact ⟨_, .termApp typed unfolds normal, only "p" [] stated⟩
      · simp [same] at answered
    | _ => simp at answered
  -- EliminateImplication
  · obtain ⟨function, stated, answered⟩ := Option.bind_eq_some_iff.mp answered
    cases function with
    | imp a b =>
      obtain ⟨actual, stated', answered⟩ := Option.bind_eq_some_iff.mp answered
      obtain ⟨rfl, conclusion⟩ := Option.ite_none_right_eq_some.mp answered
      cases Option.some.inj conclusion
      refine ⟨_, .proofApp (p := actual), fun premise member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨"p", [], stated⟩
      · exact only (J := ⟨Γ, actual⟩) "q" [] stated' premise member
    | _ => simp at answered
  -- IntroduceImplication
  · obtain ⟨source, -, answered⟩ := Option.bind_eq_some_iff.mp answered
    obtain ⟨type, typed, answered⟩ := Option.bind_eq_some_iff.mp answered
    by_cases same : type = .prop
    · subst same
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at answered
      obtain ⟨a, normal, answered⟩ := Option.bind_eq_some_iff.mp answered
      obtain ⟨b, stated, conclusion⟩ := Option.bind_eq_some_iff.mp answered
      cases Option.some.inj conclusion
      exact ⟨_, .proofLam typed normal, only "b" [_] stated⟩
    · simp [same] at answered
  -- IntroduceTerm
  · obtain ⟨a, -, answered⟩ := Option.bind_eq_some_iff.mp answered
    cases formed : a.plainWellFormed Γ.typeDepth <;> simp only [formed, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at answered
    obtain ⟨body, stated, conclusion⟩ := Option.bind_eq_some_iff.mp answered
    cases Option.some.inj conclusion
    exact ⟨_, .termLam formed, only "b" [_] stated⟩
  -- EliminateType
  · obtain ⟨a, -, answered⟩ := Option.bind_eq_some_iff.mp answered
    cases formed : a.plainWellFormed Γ.typeDepth <;> simp only [formed, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at answered
    obtain ⟨function, stated, answered⟩ := Option.bind_eq_some_iff.mp answered
    cases function with
    | typeAll body =>
      cases Option.some.inj answered
      exact ⟨_, .typeApp formed, only "p" [] stated⟩
    | _ => simp at answered
  -- IntroduceType
  · obtain ⟨closed, answered⟩ := Option.ite_none_right_eq_some.mp answered
    simp only [Bool.and_eq_true, List.isEmpty_iff] at closed
    obtain ⟨body, stated, conclusion⟩ := Option.bind_eq_some_iff.mp answered
    cases Option.some.inj conclusion
    exact ⟨_, .typeLam closed.1 closed.2, only "b" [_] stated⟩

/-- Operands given by name. -/
def named (table : List (String × Value)) : Valuation Value := fun name _ =>
  (table.lookup name).getD .undefined

/-- The clause that answers for the outermost former of a proof term. -/
def clauseName : Pf → String
  | .hyp _ => "Hypothesis"
  | .known _ => "Cite"
  | .gpa _ => "Incomplete"
  | .termApp _ _ => "EliminateTerm"
  | .proofApp _ _ => "EliminateImplication"
  | .proofLam _ _ => "IntroduceImplication"
  | .termLam _ _ => "IntroduceTerm"
  | .typeApp _ _ => "EliminateType"
  | .typeLam _ => "IntroduceType"

/-- The operands of that clause: each immediate subproof is read as what it proves, a term, a type and a
name as themselves, and a hypothesis as the variable that its index finds in the context. -/
def parts (environment : Environment) (fuel : Nat) (Γ : Context) : Pf → List (String × Value)
  | .hyp index => [("x", .var ⟨.hypothesis, levelOf Γ.hypotheses.length index⟩)]
  | .known h => [("h", .literal h)]
  | .gpa h => [("h", .literal h)]
  | .termApp p x => [("p", .proved (proposition? environment fuel p)), ("x", .term fun _ => some x)]
  | .proofApp p q =>
      [("p", .proved (proposition? environment fuel p)), ("q", .proved (proposition? environment fuel q))]
  | .proofLam t p => [("t", .term fun _ => some t), ("b", .proved (proposition? environment fuel p))]
  | .termLam a p => [("a", .type fun _ => some a), ("b", .proved (proposition? environment fuel p))]
  | .typeApp p a => [("p", .proved (proposition? environment fuel p)), ("a", .type fun _ => some a)]
  | .typeLam p => [("b", .proved (proposition? environment fuel p))]

/-! The step of each proof former, at operands that read as the parts of a proof where these stand. -/

theorem step_hyp {x : Value} {index : Nat} {Γ : Context}
    (here : x.index .hypothesis Γ = if index < Γ.hypotheses.length then some index else none) :
    (unary environment fuel "Hyp" x).proved? Γ = proposition? environment fuel (.hyp index) Γ := by
  by_cases inside : index < Γ.hypotheses.length
  · simp [unary, here, inside, proposition?, sideConditions]
  · simp [unary, here, inside, proposition?, sideConditions, infers, inferProof]

theorem step_termApp {x y : Value} {p : Pf} {t : Tm} {Γ : Context}
    (function : x.proved? Γ = proposition? environment fuel p Γ) (argument : y.term? Γ = some t) :
    (binary environment fuel "TermApp" x y).proved? Γ = proposition? environment fuel (.termApp p t) Γ := by
  by_cases safe : Protected t
  · cases formed : sideConditions Γ.typeDepth p with
    | false => simp [binary, function, proposition?, sideConditions, formed]
    | true =>
      cases inferred : inferProof environment fuel Γ.typeDepth Γ.terms Γ.hypotheses p with
      | none => simp [binary, function, proposition?, sideConditions, safe, formed, infers, inferProof, inferred]
      | some proposition =>
        cases proposition <;> simp [binary, function, argument, typeOf, proposition?, sideConditions, safe, formed,
          infers, inferProof, inferred]
  · rw [show proposition? environment fuel (.termApp p t) Γ = none by simp [proposition?, sideConditions, safe]]
    cases value : x.proved? Γ with
    | none => simp [binary, value]
    | some proposition => cases proposition <;> simp [binary, value, argument, typeOf, safe]

theorem step_proofApp {x y : Value} {p q : Pf} {Γ : Context}
    (function : x.proved? Γ = proposition? environment fuel p Γ)
    (argument : y.proved? Γ = proposition? environment fuel q Γ) :
    (binary environment fuel "ProofApp" x y).proved? Γ = proposition? environment fuel (.proofApp p q) Γ := by
  cases formed : sideConditions Γ.typeDepth p with
  | false => simp [binary, function, proposition?, sideConditions, formed]
  | true =>
    cases formed' : sideConditions Γ.typeDepth q <;>
      cases inferred : inferProof environment fuel Γ.typeDepth Γ.terms Γ.hypotheses p with
      | none => simp [binary, function, proposition?, sideConditions, formed, formed', infers, inferProof,
          inferred]
      | some proposition =>
        cases proposition <;>
          simp [binary, function, argument, proposition?, sideConditions, formed, formed', infers, inferProof,
            inferred]

theorem step_proofLam {x y : Value} {t : Tm} {p : Pf} {Γ : Context} (hypothesis : x.term? Γ = some t)
    (body : ∀ normalized, (y.opened (fresh .hypothesis Γ)).proved? (Γ.proofBinder normalized) =
      proposition? environment fuel p (Γ.proofBinder normalized)) :
    (binary environment fuel "ProofLam" x y).proved? Γ = proposition? environment fuel (.proofLam t p) Γ := by
  by_cases safe : Protected t
  · cases formed : sideConditions Γ.typeDepth p <;>
      simp only [proposition?, infers, Context.proofBinder, formed, Bool.false_eq_true, ↓reduceIte] at body <;>
      simp [binary, hypothesis, body, typeOf, proposition?, sideConditions, safe, formed, infers, inferProof,
        Context.proofBinder]
  · simp [binary, hypothesis, typeOf, proposition?, sideConditions, safe]

theorem step_termLam {x y : Value} {a : Tp} {p : Pf} {Γ : Context} (domain : x.type? Γ = some a)
    (body : (y.opened (fresh .term Γ)).proved? (Γ.termBinder a) =
      proposition? environment fuel p (Γ.termBinder a)) :
    (binary environment fuel "TermLam" x y).proved? Γ = proposition? environment fuel (.termLam a p) Γ := by
  cases formed : sideConditions Γ.typeDepth p <;>
    simp only [proposition?, infers, Context.termBinder, formed, Bool.false_eq_true, ↓reduceIte] at body <;>
    simp [binary, domain, body, proposition?, sideConditions, formed, infers, inferProof, Context.termBinder]

theorem step_typeApp {x y : Value} {p : Pf} {a : Tp} {Γ : Context}
    (function : x.proved? Γ = proposition? environment fuel p Γ) (argument : y.type? Γ = some a) :
    (binary environment fuel "ProofTypeApp" x y).proved? Γ = proposition? environment fuel (.typeApp p a) Γ := by
  cases plain : a.plainWellFormed Γ.typeDepth with
  | false => simp [binary, argument, proposition?, sideConditions, plain]
  | true =>
    cases formed : sideConditions Γ.typeDepth p with
    | false => simp [binary, function, argument, proposition?, sideConditions, plain, formed]
    | true =>
      cases inferred : inferProof environment fuel Γ.typeDepth Γ.terms Γ.hypotheses p with
      | none => simp [binary, function, argument, proposition?, sideConditions, plain, formed, infers,
          inferProof, inferred]
      | some proposition =>
        cases proposition <;>
          simp [binary, function, argument, proposition?, sideConditions, plain, formed, infers, inferProof,
            inferred]

theorem step_typeLam {x : Value} {p : Pf} {Γ : Context}
    (body : Γ.terms = [] → Γ.hypotheses = [] → (x.opened (fresh .type Γ)).proved? Γ.typeBinder =
      proposition? environment fuel p Γ.typeBinder) :
    (unary environment fuel "ProofTypeLam" x).proved? Γ = proposition? environment fuel (.typeLam p) Γ := by
  by_cases closed : Γ.terms = [] ∧ Γ.hypotheses = []
  · replace body := body closed.1 closed.2
    cases formed : sideConditions (Γ.typeDepth + 1) p <;>
      simp only [proposition?, infers, Context.typeBinder, formed, Bool.false_eq_true, ↓reduceIte] at body <;>
      simp [unary, body, closed, proposition?, sideConditions, formed, infers, inferProof, Context.typeBinder]
  · simp [unary, closed, proposition?, infers, inferProof]

/-- **The questions are the checker's steps.** The question about a proof, asked at the readings of its
immediate subproofs, has the value that the checker gives the whole proof, in every context. -/
theorem question_proof (proof : Pf) (Γ : Context) :
    ∃ clause ∈ definition.rewrites, clause.name = clauseName proof ∧
      (question (host environment fuel) clause (named (parts environment fuel Γ proof))).proved? Γ =
        proposition? environment fuel proof Γ := by
  suffices asked : ∃ (position : Nat) (inside : position < definition.rewrites.length),
      definition.rewrites[position].name = clauseName proof ∧
      (eval (host environment fuel) (outerValuation (depths definition.rewrites[position])
        (named (parts environment fuel Γ proof))) [] definition.rewrites[position].left).proved? Γ =
          proposition? environment fuel proof Γ by
    obtain ⟨position, inside, name, same⟩ := asked
    exact ⟨_, List.getElem_mem inside, name,
      by rwa [question_of_aligned (aligned_clause (List.getElem_mem inside))]⟩
  cases proof with
  | hyp index => exact ⟨10, by decide, rfl, step_hyp (indexOf_levelOf _ _)⟩
  | known h => exact ⟨11, by decide, rfl, rfl⟩
  | gpa h => exact ⟨12, by decide, rfl, rfl⟩
  | termApp p x => exact ⟨13, by decide, rfl, step_termApp rfl rfl⟩
  | proofApp p q => exact ⟨14, by decide, rfl, step_proofApp rfl rfl⟩
  | proofLam t p => exact ⟨15, by decide, rfl, step_proofLam rfl fun _ => rfl⟩
  | termLam a p => exact ⟨16, by decide, rfl, step_termLam rfl rfl⟩
  | typeApp p a => exact ⟨17, by decide, rfl, step_typeApp rfl rfl⟩
  | typeLam p => exact ⟨18, by decide, rfl, step_typeLam fun _ _ => rfl⟩

/-- A reading that proves one judgment, and nothing in any other context. -/
def stating (judgment : Judgment) : Value :=
  .proved fun Γ => if Γ = judgment.context then some judgment.proposition else none

theorem stating_states {judgment stated : Judgment} : (stating judgment).states stated ↔ stated = judgment := by
  obtain ⟨Γ, p⟩ := judgment
  obtain ⟨Δ, q⟩ := stated
  by_cases same : Δ = Γ <;> simp [stating, states, same, eq_comm]

theorem named_states {table : List (String × Value)} {name : String} {env : List Value} {judgment : Judgment}
    (stated : (named table name env).states judgment) : ∃ entry ∈ table, entry.2.states judgment := by
  unfold named at stated
  cases found : table.lookup name with
  | none => simp [found, states, proved?] at stated
  | some value =>
    rw [found] at stated
    obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨(name, value), by simp, stated⟩

/-- **Every rule answers a question**, asked at readings of its own premises. -/
theorem rule_question {premises : List Judgment} {judgment : Judgment}
    (rule : Rule environment fuel premises judgment) :
    ∃ clause ∈ definition.rewrites, ∃ operands : Valuation Value,
      (question (host environment fuel) clause operands).states judgment ∧
      ∀ name env premise, (operands name env).states premise → premise ∈ premises := by
  suffices posed : ∃ (position : Nat) (inside : position < definition.rewrites.length)
      (table : List (String × Value)),
      (eval (host environment fuel) (outerValuation (depths definition.rewrites[position]) (named table)) []
        definition.rewrites[position].left).states judgment ∧
      ∀ entry ∈ table, ∀ premise, entry.2.states premise → premise ∈ premises by
    obtain ⟨position, inside, table, answered, stated⟩ := posed
    refine ⟨_, List.getElem_mem inside, named table,
      by rwa [question_of_aligned (aligned_clause (List.getElem_mem inside))], fun name env premise states => ?_⟩
    obtain ⟨entry, member, states⟩ := named_states states
    exact stated entry member premise states
  cases rule with
  | @hyp Γ index p found =>
    refine ⟨10, by decide, [("x", .var ⟨.hypothesis, levelOf Γ.hypotheses.length index⟩)], ?_, by simp⟩
    have inside : index < Γ.hypotheses.length := (List.getElem?_eq_some_iff.mp found).1
    change (unary environment fuel "Hyp" (.var ⟨.hypothesis, levelOf Γ.hypotheses.length index⟩)).proved? Γ = some p
    simpa [unary, Value.index, level?, size, indexOf_levelOf, inside, infers, inferProof] using found
  | @known Γ name source p found normal =>
    refine ⟨11, by decide, [("h", .literal name)], ?_, by simp⟩
    change (unary environment fuel "Known" (.literal name)).proved? Γ = some p
    simp [unary, name?, infers, inferProof, found, normal]
  | @termApp Γ argument unfolded body p a typed unfolds normal =>
    refine ⟨13, by decide, [("p", stating ⟨Γ, .all a body⟩), ("x", .term fun _ => some argument)], ?_, ?_⟩
    · change (binary environment fuel "TermApp" (stating ⟨Γ, .all a body⟩) (.term fun _ => some argument)).proved? Γ =
        some p
      simp [binary, stating, typed, unfolds, normal]
    · simp [stating_states]
  | @proofApp Γ p q =>
    refine ⟨14, by decide, [("p", stating ⟨Γ, .imp p q⟩), ("q", stating ⟨Γ, p⟩)], ?_, ?_⟩
    · change (binary environment fuel "ProofApp" (stating ⟨Γ, .imp p q⟩) (stating ⟨Γ, p⟩)).proved? Γ = some q
      simp [binary, stating]
    · simp [stating_states]
  | @proofLam Γ source p q typed normal =>
    refine ⟨15, by decide, [("t", .term fun _ => some source), ("b", stating ⟨Γ.proofBinder p, q⟩)], ?_, ?_⟩
    · change (binary environment fuel "ProofLam" (.term fun _ => some source)
        (.bound fun _ => stating ⟨Γ.proofBinder p, q⟩)).proved? Γ = some (.imp p q)
      simp [binary, stating, typed, normal]
    · simp [stating_states]
  | @termLam Γ a body formed =>
    refine ⟨16, by decide, [("a", .type fun _ => some a), ("b", stating ⟨Γ.termBinder a, body⟩)], ?_, ?_⟩
    · change (binary environment fuel "TermLam" (.type fun _ => some a)
        (.bound fun _ => stating ⟨Γ.termBinder a, body⟩)).proved? Γ = some (.all a body)
      simp [binary, stating, formed]
    · simp [stating_states]
  | @typeApp Γ a body formed =>
    refine ⟨17, by decide, [("p", stating ⟨Γ, .typeAll body⟩), ("a", .type fun _ => some a)], ?_, ?_⟩
    · change (binary environment fuel "ProofTypeApp" (stating ⟨Γ, .typeAll body⟩)
        (.type fun _ => some a)).proved? Γ = some (Tm.typeInstantiate a body)
      simp [binary, stating, formed]
    · simp [stating_states]
  | @typeLam Γ body terms hypotheses =>
    refine ⟨18, by decide, [("b", stating ⟨Γ.typeBinder, body⟩)], ?_, ?_⟩
    · change (unary environment fuel "ProofTypeLam" (.bound fun _ => stating ⟨Γ.typeBinder, body⟩)).proved? Γ =
        some (.typeAll body)
      simp [unary, stating, terms, hypotheses]
    · simp [stating_states]

/-- **The definition checks the proofs of this logic**, with nothing supplied: known theorems enter
through the environment. -/
theorem checks (environment : Environment) (fuel : Nat) :
    Checks (host environment fuel) definition (ofRules (Rule environment fuel)).signature states
      fun _ => False :=
  checks_ofRules (host_satisfies environment fuel) (fun _ none => none.elim)
    (fun _ member operands _ answered => question_rule member operands answered)
    fun _ _ rule => .inr (rule_question rule)

/-- **What the definition lets one obtain is what the checker infers** from proofs that meet the side
conditions. -/
theorem obtained_iff (environment : Environment) (fuel : Nat) (judgment : Judgment) :
    Obtained (host environment fuel) definition states (fun _ => False) judgment ↔
      ∃ proof, proposition? environment fuel proof judgment.context = some judgment.proposition :=
  ((checks environment fuel).obtained_iff judgment).trans
    ((derives_iff _ judgment).symm.trans (derives_iff_proposition judgment))

/-- **Everything obtained is provable in Megalodon's own logic.** -/
theorem obtained_provable {environment : Environment} {fuel : Nat} {judgment : Judgment}
    (obtained : Obtained (host environment fuel) definition states (fun _ => False) judgment) :
    (Megalodon.signature environment fuel).Provable judgment :=
  (derives_iff _ judgment).mp
    (((derives_iff _ judgment).mpr (((checks environment fuel).obtained_iff judgment).mp obtained)).mono
      fun _ _ => Rule.source)

end Logic

/-! ## Every proof term is a closed expression with binders

A value of a built-in sort is written as an atom, as if the environment declared a constant for each name
and number that it uses. The definition has two constants of its own, and these are not free for names. -/

/-- The place, among all binders around it, of the variable that an index finds among those of its kind. A
scope lists the kinds of the binders, the innermost first. -/
def place (kind : Kind) : List Kind → Nat → Option Nat
  | [], _ => none
  | here :: scope, index =>
    if here = kind then
      match index with
      | 0 => some 0
      | index + 1 => (place kind scope index).map (· + 1)
    else (place kind scope index).map (· + 1)

/-- A type, written in a scope. -/
def writeType (scope : List Kind) : Tp → Option Pattern
  | .var index => return .apply "TypeVar" [.bvar (← place .type scope index)]
  | .base index => some (.apply "Base" [.apply index.repr []])
  | .prop => some (.apply "Prop" [])
  | .arr a b => return .apply "Arrow" [← writeType scope a, ← writeType scope b]
  | .all b => return .apply "Polymorphic" [.lambda none (← writeType (.type :: scope) b)]

/-- A name, unless it is taken by a constant of the definition. -/
def writeName (name : Name) : Option Pattern :=
  if name ∈ ["Prop", "PrefixOnly"] then none else some (.apply name [])

/-- A term, written in a scope. -/
def writeTerm (scope : List Kind) : Tm → Option Pattern
  | .db index => return .apply "Local" [.bvar (← place .term scope index)]
  | .named h => return .apply "Named" [← writeName h]
  | .prim index => some (.apply "Primitive" [.apply index.repr []])
  | .app f x => return .apply "App" [← writeTerm scope f, ← writeTerm scope x]
  | .lam a b => return .apply "Lam" [← writeType scope a, .lambda none (← writeTerm (.term :: scope) b)]
  | .imp p q => return .apply "Imp" [← writeTerm scope p, ← writeTerm scope q]
  | .all a b => return .apply "All" [← writeType scope a, .lambda none (← writeTerm (.term :: scope) b)]
  | .typeApp f a => return .apply "TypeApp" [← writeTerm scope f, ← writeType scope a]
  | .typeLam b => return .apply "TypeLam" [.lambda none (← writeTerm (.type :: scope) b)]
  | .typeAll b => return .apply "TypeAll" [.lambda none (← writeTerm (.type :: scope) b)]

/-- A proof, written in a scope. -/
def writeProof (scope : List Kind) : Pf → Option Pattern
  | .hyp index => return .apply "Hyp" [.bvar (← place .hypothesis scope index)]
  | .known h => return .apply "Known" [← writeName h]
  | .gpa h => return .apply "Hole" [← writeName h]
  | .termApp p x => return .apply "TermApp" [← writeProof scope p, ← writeTerm scope x]
  | .proofApp p q => return .apply "ProofApp" [← writeProof scope p, ← writeProof scope q]
  | .proofLam t p =>
    return .apply "ProofLam" [← writeTerm scope t, .lambda none (← writeProof (.hypothesis :: scope) p)]
  | .termLam a p => return .apply "TermLam" [← writeType scope a, .lambda none (← writeProof (.term :: scope) p)]
  | .typeApp p a => return .apply "ProofTypeApp" [← writeProof scope p, ← writeType scope a]
  | .typeLam p => return .apply "ProofTypeLam" [.lambda none (← writeProof (.type :: scope) p)]

section Written

open Value

/-- The variables of a scope, each at its level. -/
def entries : List Kind → List Value
  | [] => []
  | kind :: scope => .var ⟨kind, scope.count kind⟩ :: entries scope

/-- A context has one entry for each binder of a scope. -/
def Fits (scope : List Kind) (Γ : Context) : Prop := ∀ kind, size Γ kind = scope.count kind

theorem Fits.term {scope : List Kind} {Γ : Context} (fits : Fits scope Γ) (a : Tp) :
    Fits (.term :: scope) (Γ.termBinder a) := by
  intro kind
  have here := fits kind
  cases kind <;> simpa [size, Context.termBinder] using here

theorem Fits.hypothesis {scope : List Kind} {Γ : Context} (fits : Fits scope Γ) (p : Tm) :
    Fits (.hypothesis :: scope) (Γ.proofBinder p) := by
  intro kind
  have here := fits kind
  cases kind <;> simpa [size, Context.proofBinder] using here

theorem Fits.type {scope : List Kind} {Γ : Context} (fits : Fits scope Γ) : Fits (.type :: scope) (underType Γ) := by
  intro kind
  have here := fits kind
  cases kind <;> simpa [size, underType] using here

theorem place_entry {kind : Kind} {scope : List Kind} {index position : Nat}
    (found : place kind scope index = some position) :
    (entries scope)[position]? = some (.var ⟨kind, levelOf (scope.count kind) index⟩) ∧ index < scope.count kind := by
  induction scope generalizing index position with
  | nil => simp [place] at found
  | cons here scope ih =>
    simp only [place] at found
    split at found
    · rename_i same
      subst same
      cases index with
      | zero =>
        cases found
        simp [entries, levelOf]
      | succ index =>
        obtain ⟨inner, there, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨entry, inside⟩ := ih there
        have level : levelOf (scope.count here + 1) (index + 1) = levelOf (scope.count here) index := by
          simp only [levelOf, inside, Nat.succ_lt_succ inside, ↓reduceIte]
          omega
        simp [entries, entry, level, inside]
    · rename_i other
      obtain ⟨inner, there, rfl⟩ := Option.map_eq_some_iff.mp found
      simpa [entries, List.count_cons_of_ne other] using ih there

theorem place_lt {kind : Kind} {scope : List Kind} {index position : Nat}
    (found : place kind scope index = some position) : position < scope.length := by
  have length : ∀ scope : List Kind, (entries scope).length = scope.length := fun scope => by
    induction scope with
    | nil => rfl
    | cons _ _ ih => simp [entries, ih]
  exact length scope ▸ (List.getElem?_eq_some_iff.mp (place_entry found).1).1

/-- A written variable is read as the index that it was written for. -/
theorem place_index {kind : Kind} {scope : List Kind} {index position : Nat}
    (found : place kind scope index = some position) {Γ : Context} (fits : Fits scope Γ) (junk : Value) :
    ((entries scope)[position]?.getD junk).index kind Γ = some index := by
  obtain ⟨entry, inside⟩ := place_entry found
  simp [Value.index, level?, entry, fits kind, indexOf_levelOf, inside]

theorem Fits.entries {scope : List Kind} {Γ : Context} (fits : Fits scope Γ) (kind : Kind) :
    .var (fresh kind Γ) :: MegalodonProofs.entries scope = MegalodonProofs.entries (kind :: scope) := by
  simp only [MegalodonProofs.entries, fresh, fits kind]

theorem nullary_name {name : Name} {e : Pattern} (written : writeName name = some e) :
    e = .apply name [] ∧ nullary name = .literal name := by
  unfold writeName at written
  split at written
  · cases written
  · rename_i other
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    refine ⟨(Option.some.inj written).symm, ?_⟩
    unfold nullary
    split
    · exact absurd rfl other.1
    · exact absurd rfl other.2
    · rfl

/-- A numeral is not a constant of the definition. -/
theorem nullary_repr (index : Nat) : nullary index.repr = .literal index.repr := by
  have digits : ∀ c ∈ index.repr.toList, c.isDigit = true := fun c member =>
    Nat.isDigit_of_mem_toDigits (by omega) (by omega) (Nat.toList_repr (n := index) ▸ member)
  unfold nullary
  split
  · rename_i same
    exact absurd (digits 'P' (by rw [same]; decide)) (by decide)
  · rename_i same
    exact absurd (digits 'P' (by rw [same]; decide)) (by decide)
  · rfl

variable {environment : Environment} {fuel : Nat} {valuation : Valuation Value}

theorem type_written {a : Tp} {scope : List Kind} {e : Pattern} (written : writeType scope a = some e) {Γ : Context}
    (fits : Fits scope Γ) : (eval (host environment fuel) valuation (entries scope) e).type? Γ = some a := by
  induction a generalizing scope e Γ with
  | var index =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    simp [eval, evalList, host, operation, unary, place_index found fits]
  | base index =>
    cases written
    simp [eval, evalList, host, operation, unary, nullary_repr, index?, Nat.toNat?_repr]
  | prop => cases written; rfl
  | arr a b one two =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    have one := one first fits
    have two := two second fits
    simp only [host] at one two
    simp [eval, evalList, host, operation, binary, one, two]
  | all b ih =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨_, inner, rfl⟩ := written
    have ih := ih inner fits.type
    simp only [host, ← fits.entries] at ih
    simp [eval, evalList, host, operation, unary, ih]

theorem term_written {t : Tm} {scope : List Kind} {e : Pattern} (written : writeTerm scope t = some e) {Γ : Context}
    (fits : Fits scope Γ) : (eval (host environment fuel) valuation (entries scope) e).term? Γ = some t := by
  induction t generalizing scope e Γ with
  | db index =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    simp [eval, evalList, host, operation, unary, place_index found fits]
  | named h =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, literal⟩ := nullary_name named
    simp [eval, evalList, host, operation, unary, literal, name?]
  | prim index =>
    cases written
    simp [eval, evalList, host, operation, unary, nullary_repr, index?, Nat.toNat?_repr]
  | app f x one two =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    have one := one first fits
    have two := two second fits
    simp only [host] at one two
    simp [eval, evalList, host, operation, binary, one, two]
  | imp p q one two =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    have one := one first fits
    have two := two second fits
    simp only [host] at one two
    simp [eval, evalList, host, operation, binary, one, two]
  | lam a b ih =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, domain, _, inner, rfl⟩ := written
    have domain := type_written (environment := environment) (fuel := fuel) (valuation := valuation) domain fits
    have ih := ih inner (fits.term a)
    simp only [host, ← fits.entries] at domain ih
    simp [eval, evalList, host, operation, binary, domain, ih]
  | all a b ih =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, domain, _, inner, rfl⟩ := written
    have domain := type_written (environment := environment) (fuel := fuel) (valuation := valuation) domain fits
    have ih := ih inner (fits.term a)
    simp only [host, ← fits.entries] at domain ih
    simp [eval, evalList, host, operation, binary, domain, ih]
  | typeApp f a ih =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    have ih := ih first fits
    have argument := type_written (environment := environment) (fuel := fuel) (valuation := valuation) second fits
    simp only [host] at ih argument
    simp [eval, evalList, host, operation, binary, ih, argument]
  | typeLam b ih =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, inner, rfl⟩ := written
    have ih := ih inner fits.type
    simp only [host, ← fits.entries] at ih
    simp [eval, evalList, host, operation, unary, ih]
  | typeAll b ih =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, inner, rfl⟩ := written
    have ih := ih inner fits.type
    simp only [host, ← fits.entries] at ih
    simp [eval, evalList, host, operation, unary, ih]

/-- **A written proof is read as the checker reads the proof term**, in every context of its scope. -/
theorem proof_written {proof : Pf} {scope : List Kind} {e : Pattern} (written : writeProof scope proof = some e)
    {Γ : Context} (fits : Fits scope Γ) :
    (eval (host environment fuel) valuation (entries scope) e).proved? Γ = proposition? environment fuel proof Γ := by
  induction proof generalizing scope e Γ with
  | hyp index =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    have inside := (place_entry found).2
    refine step_hyp ?_
    simp only [eval, List.getD_eq_getElem?_getD, place_index found fits, ← fits .hypothesis, size] at inside ⊢
    simp [inside]
  | known h =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, literal⟩ := nullary_name named
    simp [eval, evalList, host, operation, unary, literal, name?, proposition?, sideConditions]
  | gpa h =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, literal⟩ := nullary_name named
    simp [eval, evalList, host, operation, unary, literal, name?, proposition?, sideConditions]
  | termApp p x ih =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    exact step_termApp (ih first fits) (term_written second fits)
  | proofApp p q one two =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    exact step_proofApp (one first fits) (two second fits)
  | proofLam t p ih =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, inner, rfl⟩ := written
    refine step_proofLam (term_written first fits) fun normalized => ?_
    have ih := ih inner (fits.hypothesis normalized)
    rwa [← fits.entries] at ih
  | termLam a p ih =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, domain, _, inner, rfl⟩ := written
    refine step_termLam (type_written domain fits) ?_
    have ih := ih inner (fits.term a)
    rwa [← fits.entries] at ih
  | typeApp p a ih =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, first, _, second, rfl⟩ := written
    exact step_typeApp (ih first fits) (type_written second fits)
  | typeLam p ih =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, inner, rfl⟩ := written
    refine step_typeLam fun terms hypotheses => ?_
    have ih := ih inner (underType_closed terms hypotheses ▸ fits.type)
    rwa [← fits.entries] at ih

theorem place_total {kind : Kind} {scope : List Kind} {index : Nat} (inside : index < scope.count kind) :
    ∃ position, place kind scope index = some position := by
  induction scope generalizing index with
  | nil => simp at inside
  | cons here scope ih =>
    simp only [place]
    split
    · rename_i same
      subst same
      cases index with
      | zero => exact ⟨0, rfl⟩
      | succ index =>
        obtain ⟨position, found⟩ := ih (by simpa using inside)
        exact ⟨position + 1, by simp [found]⟩
    · rename_i other
      obtain ⟨position, found⟩ := ih (by simpa [List.count_cons_of_ne other] using inside)
      exact ⟨position + 1, by simp [found]⟩

/-- An environment that declares nothing under the names of the definition's constants. -/
def Apart (environment : Environment) : Prop :=
  ∀ name ∈ ["Prop", "PrefixOnly"], environment.lookupTerm? name = none ∧ environment.lookupKnown? name = none

/-- A plain type can be written in its scope, -/
theorem writeType_total {a : Tp} {scope : List Kind} (plain : a.plainWellFormed (scope.count .type) = true) :
    ∃ e, writeType scope a = some e := by
  induction a with
  | var index =>
    obtain ⟨position, found⟩ := place_total (of_decide_eq_true plain)
    exact ⟨_, by simp [writeType, found]; rfl⟩
  | base | prop => exact ⟨_, rfl⟩
  | arr a b one two =>
    simp only [Tp.plainWellFormed, Bool.and_eq_true] at plain
    obtain ⟨_, first⟩ := one plain.1
    obtain ⟨_, second⟩ := two plain.2
    exact ⟨_, by simp [writeType, first, second]; rfl⟩
  | all => simp [Tp.plainWellFormed] at plain

/-- and so can a term that has a type, -/
theorem writeTerm_total (apart : Apart environment) {t : Tm} {scope : List Kind} {Γ : List Tp} {type : Tp}
    (entries : Γ.length = scope.count .term)
    (typed : inferTerm environment (scope.count .type) Γ t = some type) : ∃ e, writeTerm scope t = some e := by
  induction t generalizing scope Γ type with
  | db index =>
    obtain ⟨position, found⟩ := place_total (scope := scope) (entries ▸ (List.getElem?_eq_some_iff.mp typed).1)
    exact ⟨_, by simp [writeTerm, found]; rfl⟩
  | named h =>
    have free : h ∉ ["Prop", "PrefixOnly"] := fun taken => by simp [inferTerm, (apart h taken).1] at typed
    exact ⟨_, by simp only [writeTerm, writeName, free, ↓reduceIte]; rfl⟩
  | prim => exact ⟨_, rfl⟩
  | app f x one two =>
    simp only [inferTerm] at typed
    obtain ⟨_, first, typed⟩ := Option.bind_eq_some_iff.mp typed
    split at typed
    · obtain ⟨_, second, -⟩ := Option.bind_eq_some_iff.mp typed
      obtain ⟨_, first⟩ := one entries first
      obtain ⟨_, second⟩ := two entries second
      exact ⟨_, by simp [writeTerm, first, second]; rfl⟩
    · cases typed
  | imp p q one two =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨first, second, -⟩ := typed
    obtain ⟨_, first⟩ := one entries first
    obtain ⟨_, second⟩ := two entries second
    exact ⟨_, by simp [writeTerm, first, second]; rfl⟩
  | lam a b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨plain, _, inner, -⟩ := typed
    obtain ⟨_, domain⟩ := writeType_total plain
    obtain ⟨_, inner⟩ := ih (scope := .term :: scope) (Γ := a :: Γ) (by simp [entries]) (by simpa using inner)
    exact ⟨_, by simp [writeTerm, domain, inner]; rfl⟩
  | all a b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨plain, inner, -⟩ := typed
    obtain ⟨_, domain⟩ := writeType_total plain
    obtain ⟨_, inner⟩ := ih (scope := .term :: scope) (Γ := a :: Γ) (by simp [entries]) (by simpa using inner)
    exact ⟨_, by simp [writeTerm, domain, inner]; rfl⟩
  | typeApp f a ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨plain, _, inner, -⟩ := typed
    obtain ⟨_, argument⟩ := writeType_total plain
    obtain ⟨_, inner⟩ := ih entries inner
    exact ⟨_, by simp [writeTerm, inner, argument]; rfl⟩
  | typeLam b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨_, inner, -⟩ := typed
    obtain ⟨_, inner⟩ := ih (scope := .type :: scope) (Γ := Γ.map (Tp.shift 0 1)) (by simpa using entries)
      (by simpa using inner)
    exact ⟨_, by simp [writeTerm, inner]; rfl⟩
  | typeAll => cases typed

/-- and every proof that proves something. -/
theorem writeProof_total (apart : Apart environment) {proof : Pf} {Γ : Context} {p : Tm}
    (accepted : proposition? environment fuel proof Γ = some p) {scope : List Kind} (fits : Fits scope Γ) :
    ∃ e, writeProof scope proof = some e := by
  obtain ⟨formed, inferred⟩ := Option.ite_none_right_eq_some.mp accepted
  have proves := proves_of_infer inferred
  clear accepted inferred
  have types : ∀ {scope : List Kind} {Γ : Context}, Fits scope Γ → Γ.typeDepth = scope.count .type :=
    fun fits => fits .type
  have terms : ∀ {scope : List Kind} {Γ : Context}, Fits scope Γ → Γ.terms.length = scope.count .term :=
    fun fits => fits .term
  have hypotheses : ∀ {scope : List Kind} {Γ : Context}, Fits scope Γ →
      Γ.hypotheses.length = scope.count .hypothesis := fun fits => fits .hypothesis
  induction proves generalizing scope with
  | hyp found =>
    obtain ⟨position, found⟩ := place_total (hypotheses fits ▸ (List.getElem?_eq_some_iff.mp found).1)
    exact ⟨_, by simp [writeProof, found]; rfl⟩
  | @known _ h _ _ found _ =>
    have free : h ∉ ["Prop", "PrefixOnly"] := fun taken => by simp [(apart h taken).2] at found
    exact ⟨_, by simp only [writeProof, writeName, free, ↓reduceIte]; rfl⟩
  | termApp _ typed _ _ ih =>
    simp only [sideConditions, Bool.and_eq_true] at formed
    obtain ⟨_, function⟩ := ih fits formed.2
    obtain ⟨_, argument⟩ := writeTerm_total apart (terms fits) (types fits ▸ typed)
    exact ⟨_, by simp [writeProof, function, argument]; rfl⟩
  | proofApp _ _ first second =>
    simp only [sideConditions, Bool.and_eq_true] at formed
    obtain ⟨_, function⟩ := first fits formed.1
    obtain ⟨_, argument⟩ := second fits formed.2
    exact ⟨_, by simp [writeProof, function, argument]; rfl⟩
  | termLam plain _ ih =>
    obtain ⟨_, domain⟩ := writeType_total (types fits ▸ plain)
    obtain ⟨_, body⟩ := ih (fits.term _) formed
    exact ⟨_, by simp [writeProof, domain, body]; rfl⟩
  | proofLam typed _ _ ih =>
    obtain ⟨_, hypothesis⟩ := writeTerm_total apart (terms fits) (types fits ▸ typed)
    simp only [sideConditions, Bool.and_eq_true] at formed
    obtain ⟨_, body⟩ := ih (fits.hypothesis _) formed.2
    exact ⟨_, by simp [writeProof, hypothesis, body]; rfl⟩
  | typeApp _ ih =>
    simp only [sideConditions, Bool.and_eq_true] at formed
    obtain ⟨_, function⟩ := ih fits formed.2
    obtain ⟨_, argument⟩ := writeType_total (types fits ▸ formed.1)
    exact ⟨_, by simp [writeProof, function, argument]; rfl⟩
  | typeLam closed closed' _ ih =>
    obtain ⟨_, body⟩ := ih (underType_closed closed closed' ▸ fits.type) formed
    exact ⟨_, by simp [writeProof, body]; rfl⟩

/-- **The logic proves exactly what written proofs state** when the definition is asked about them, in
every context. -/
theorem derivable_iff_written (apart : Apart environment) (judgment : Judgment) {scope : List Kind}
    (fits : Fits scope judgment.context) :
    Derives (Rule environment fuel) judgment ↔ ∃ proof e, writeProof scope proof = some e ∧
      (eval (host environment fuel) valuation (MegalodonProofs.entries scope)
        (.apply "prove" [e])).states judgment := by
  have asked : ∀ {proof e}, writeProof scope proof = some e →
      ((eval (host environment fuel) valuation (MegalodonProofs.entries scope) (.apply "prove" [e])).states judgment ↔
        proposition? environment fuel proof judgment.context = some judgment.proposition) := by
    intro proof e written
    rw [← proof_written (valuation := valuation) written fits]
    rfl
  rw [derives_iff_proposition]
  constructor
  · rintro ⟨proof, accepted⟩
    obtain ⟨e, written⟩ := writeProof_total apart accepted fits
    exact ⟨proof, e, written, (asked written).mpr accepted⟩
  · rintro ⟨proof, e, written, stated⟩
    exact ⟨proof, (asked written).mp stated⟩

end Written

/-! ## Running the clauses on a whole proof

A clause answers a question about a proof by questions about its parts. Run on a whole proof, the clauses
leave an expression over the operations, and this is all that a runtime has to compute. -/

/-- The names and numerals of the constants in a type, -/
def typeConstants : Tp → List String
  | .var _ | .prop => []
  | .base index => [index.repr]
  | .arr a b => typeConstants a ++ typeConstants b
  | .all b => typeConstants b

/-- in a term, -/
def termConstants : Tm → List String
  | .db _ => []
  | .named h => [h]
  | .prim index => [index.repr]
  | .app f x => termConstants f ++ termConstants x
  | .imp p q => termConstants p ++ termConstants q
  | .lam a b | .all a b => typeConstants a ++ termConstants b
  | .typeApp f a => termConstants f ++ typeConstants a
  | .typeLam b | .typeAll b => termConstants b

/-- and in a proof. -/
def proofConstants : Pf → List String
  | .hyp _ => []
  | .known h | .gpa h => [h]
  | .termApp p x => proofConstants p ++ termConstants x
  | .proofApp p q => proofConstants p ++ proofConstants q
  | .proofLam t p => termConstants t ++ proofConstants p
  | .termLam a p => typeConstants a ++ proofConstants p
  | .typeApp p a => proofConstants p ++ typeConstants a
  | .typeLam p => proofConstants p

/-- What a runtime performs: the formers of types and terms, which the answers mention, and the operations
with which the definition answers. The questions and the proof formers are not among them. -/
def performing : List String :=
  ["TypeVar", "Base", "Prop", "Arrow", "Polymorphic", "Local", "Named", "Primitive", "App", "Lam", "Imp", "All",
    "TypeApp", "TypeLam", "TypeAll", "Lookup", "Declared", "BuiltinType", "PrefixOnly", "Plain", "Domain", "Range",
    "Specialize", "UnderTerm", "Expect", "CheckClosed", "Assumption", "Citation", "MissingProof", "Head", "DomainOf",
    "Antecedent", "Consequent", "OpenTerm", "OpenType", "Discharge", "Generalize", "GeneralizeType", "CheckType",
    "CheckConversion", "ClosedContext"]

section Runs

open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (arity filled filledList fires placed)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)

variable {names : List String}

/-- Each clause answers without conditions and at every instance of its question, and an operand depends on the
binders under which the question introduces it. -/
theorem clauses_fire : definition.rewrites.all (fun clause => clause.premises.isEmpty &&
    fires clause (declaration clause) && clause.left.freeFvarNames.all fun name =>
      arity (declaration clause) name == depths clause name) = true := by
  decide +kernel

/-- **A clause answers its question at any operands**: expressions in the scope of the binders around them and of
`ambient` variables bound outside. -/
theorem clause_step (n ambient : Nat) (inside : n < definition.rewrites.length) (operands : String → Pattern)
    (fits : ∀ name ∈ definition.rewrites[n].left.freeFvarNames,
      (operands name).isWellScopedAt (ambient + depths definition.rewrites[n] name) = true) :
    Rewrites definition (questionTerm definition.rewrites[n] operands)
      (answerTerm definition.rewrites[n] operands) := by
  have shape := List.all_eq_true.mp clauses_fire _ (List.getElem_mem inside)
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at shape
  refine .here (List.getElem_mem inside) shape.1.1
    (answers_instance (ambient := ambient) shape.1.2 fun name member => ?_)
  rw [shape.2 name member, Nat.add_comm]
  exact fits name member

/-- **A run of the clauses to its end**: what is left is an expression over the operations `names`. -/
structure Run (names : List String) (asked answered : Pattern) : Prop where
  steps : Relation.ReflTransGen (Rewrites definition) asked answered
  plain : noExplicitSubst answered = true
  performed : ∀ name ∈ ProofLanguage.operations answered, name ∈ names

/-- The clauses have a run to its end from the expression. -/
def Settles (names : List String) (asked : Pattern) : Prop := ∃ answered, Run names asked answered

namespace Settles

theorem bvar (index : Nat) : Settles names (.bvar index) :=
  ⟨_, .refl, rfl, by simp [ProofLanguage.operations]⟩

theorem lambda {name : Option String} {body : Pattern} (settles : Settles names body) :
    Settles names (.lambda name body) := by
  obtain ⟨answered, ran, plain, inside⟩ := settles
  exact ⟨.lambda name answered, ran.lift (Pattern.lambda name) fun _ _ step => .under name step, plain, inside⟩

theorem apply {name : String} {arguments : List Pattern} (inside : name ∈ names)
    (settle : ∀ e ∈ arguments, Settles names e) : Settles names (.apply name arguments) := by
  have each : ∀ before, ∃ answers,
      Relation.ReflTransGen (Rewrites definition) (.apply name (before ++ arguments))
        (.apply name (before ++ answers)) ∧
      allNoExplicitSubst answers = true ∧ ∀ name ∈ ProofLanguage.operationsList answers, name ∈ names := by
    induction arguments with
    | nil => exact fun _ => ⟨[], .refl, rfl, by simp [ProofLanguage.operationsList]⟩
    | cons e es rest =>
      intro before
      obtain ⟨answer, ran, plain, performed⟩ := settle e List.mem_cons_self
      obtain ⟨answers, rans, plains, allPerformed⟩ :=
        rest (fun e member => settle e (List.mem_cons_of_mem _ member)) (before ++ [answer])
      refine ⟨answer :: answers, (ran.lift (fun part => Pattern.apply name (before ++ part :: es))
        fun _ _ step => .argument name before es step).trans (by simpa using rans), ?_, ?_⟩
      · simp [allNoExplicitSubst, plain, plains]
      · simp only [ProofLanguage.operationsList, List.mem_append]
        exact fun name member => member.elim (performed name) (allPerformed name)
  obtain ⟨answers, ran, plain, performed⟩ := each []
  refine ⟨.apply name answers, ran, plain, ?_⟩
  simp only [ProofLanguage.operations, List.mem_cons]
  rintro _ (rfl | member)
  · exact inside
  · exact performed _ member

/-- A question settles when the answer of its clause does. -/
theorem clause (n ambient : Nat) (inside : n < definition.rewrites.length) (operands : String → Pattern)
    {asked : Pattern} (same : questionTerm definition.rewrites[n] operands = asked)
    (fits : ∀ name ∈ definition.rewrites[n].left.freeFvarNames,
      (operands name).isWellScopedAt (ambient + depths definition.rewrites[n] name) = true)
    (settles : Settles names (answerTerm definition.rewrites[n] operands)) : Settles names asked := by
  subst same
  obtain ⟨answered, ran, plain, performed⟩ := settles
  exact ⟨answered, .head (clause_step n ambient inside operands fits) ran, plain, performed⟩

end Settles

/-- An answer, with the operands in their places, settles by what is known about them. -/
local macro "settle" performs:term : tactic => `(tactic| (
  try simp (decide := true) only [answerTerm, definition, declaration, List.getElem_cons_succ, List.getElem_cons_zero,
    Option.getD_none, Option.getD_some, filled, filledList, placed, ↓reduceIte, String.reduceEq, imp_self]
  repeat' first
  | assumption
  | exact List.forall_mem_nil _
  | exact Settles.bvar _
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  | refine Settles.lambda ?_
  | refine Settles.apply ($performs _ (by decide)) ?_))

/-- An expression stays in its scope when its parts do. -/
local macro "scoped" : tactic => `(tactic| (
  simp only [Pattern.isWellScopedAt, Pattern.isWellScopedListAt, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals assumption))

/-- What holds of one operand, or of two, holds of the operands of a clause that has no more. -/
theorem one {P : String → Prop} {a : String} (first : P a) : ∀ name ∈ [a], P name := by simpa

theorem two {P : String → Prop} {a b : String} (first : P a) (second : P b) : ∀ name ∈ [a, b], P name := by
  simp [first, second]

/-- A type can be mentioned in an answer. -/
theorem type_settles {a : Tp} {scope : List Kind} {e : Pattern} (written : writeType scope a = some e)
    (performs : ∀ name ∈ performing, name ∈ names) (constants : ∀ name ∈ typeConstants a, name ∈ names) :
    e.isWellScopedAt scope.length = true ∧ Settles names e := by
  induction a generalizing scope e with
  | var index =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    have inside := place_lt found
    exact ⟨by scoped, by settle performs⟩
  | base index =>
    cases written
    have numeral : Settles names (.apply index.repr []) :=
      .apply (constants _ (by simp [typeConstants])) (List.forall_mem_nil _)
    exact ⟨rfl, by settle performs⟩
  | prop =>
    cases written
    exact ⟨rfl, by settle performs⟩
  | arr a b first second =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨a', writtenA, b', writtenB, rfl⟩ := written
    simp only [typeConstants, List.mem_append] at constants
    obtain ⟨scopedA, settleA⟩ := first writtenA fun name member => constants name (.inl member)
    obtain ⟨scopedB, settleB⟩ := second writtenB fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs⟩
  | all b body =>
    simp [writeType, Option.bind_eq_some_iff] at written
    obtain ⟨b', writtenB, rfl⟩ := written
    obtain ⟨scopedB, settleB⟩ := body writtenB constants
    exact ⟨by scoped, by settle performs⟩

/-- A term can be mentioned in an answer, and the clauses answer the question about its type. -/
theorem term_settles {t : Tm} {scope : List Kind} {e : Pattern} (written : writeTerm scope t = some e)
    (performs : ∀ name ∈ performing, name ∈ names) (constants : ∀ name ∈ termConstants t, name ∈ names) :
    e.isWellScopedAt scope.length = true ∧ Settles names e ∧ Settles names (.apply "infer" [e]) := by
  induction t generalizing scope e with
  | db index =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    have inside := place_lt found
    exact ⟨by scoped, by settle performs,
      .clause 0 scope.length (by decide) (fun _ => .bvar position) (by rfl)
        (one (decide_eq_true inside)) (by settle performs)⟩
  | named h =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, _⟩ := nullary_name named
    have constant : Settles names (.apply h []) :=
      .apply (constants _ (by simp [termConstants])) (List.forall_mem_nil _)
    exact ⟨rfl, by settle performs,
      .clause 1 scope.length (by decide) (fun _ => .apply h []) (by rfl)
        (one rfl) (by settle performs)⟩
  | prim index =>
    cases written
    have constant : Settles names (.apply index.repr []) :=
      .apply (constants _ (by simp [termConstants])) (List.forall_mem_nil _)
    exact ⟨rfl, by settle performs,
      .clause 2 scope.length (by decide) (fun _ => .apply index.repr []) (by rfl)
        (one rfl) (by settle performs)⟩
  | app f x first second =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨f', writtenF, x', writtenX, rfl⟩ := written
    simp only [termConstants, List.mem_append] at constants
    obtain ⟨scopedF, settleF, inferF⟩ := first writtenF fun name member => constants name (.inl member)
    obtain ⟨scopedX, settleX, inferX⟩ := second writtenX fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs,
      .clause 3 scope.length (by decide) (fun | "f" => f' | _ => x') (by rfl)
        (two scopedF scopedX) (by settle performs)⟩
  | lam a b body =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨a', writtenA, b', writtenB, rfl⟩ := written
    simp only [termConstants, List.mem_append] at constants
    obtain ⟨scopedA, settleA⟩ := type_settles writtenA performs fun name member => constants name (.inl member)
    obtain ⟨scopedB, settleB, inferB⟩ := body writtenB fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs,
      .clause 4 scope.length (by decide) (fun | "a" => a' | _ => b') (by rfl)
        (two scopedA scopedB) (by settle performs)⟩
  | imp p q first second =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨p', writtenP, q', writtenQ, rfl⟩ := written
    simp only [termConstants, List.mem_append] at constants
    obtain ⟨scopedP, settleP, inferP⟩ := first writtenP fun name member => constants name (.inl member)
    obtain ⟨scopedQ, settleQ, inferQ⟩ := second writtenQ fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs,
      .clause 5 scope.length (by decide) (fun | "p" => p' | _ => q') (by rfl)
        (two scopedP scopedQ) (by settle performs)⟩
  | all a b body =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨a', writtenA, b', writtenB, rfl⟩ := written
    simp only [termConstants, List.mem_append] at constants
    obtain ⟨scopedA, settleA⟩ := type_settles writtenA performs fun name member => constants name (.inl member)
    obtain ⟨scopedB, settleB, inferB⟩ := body writtenB fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs,
      .clause 6 scope.length (by decide) (fun | "a" => a' | _ => b') (by rfl)
        (two scopedA scopedB) (by settle performs)⟩
  | typeApp f a function =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨f', writtenF, a', writtenA, rfl⟩ := written
    simp only [termConstants, List.mem_append] at constants
    obtain ⟨scopedF, settleF, inferF⟩ := function writtenF fun name member => constants name (.inl member)
    obtain ⟨scopedA, settleA⟩ := type_settles writtenA performs fun name member => constants name (.inr member)
    exact ⟨by scoped, by settle performs,
      .clause 7 scope.length (by decide) (fun | "f" => f' | _ => a') (by rfl)
        (two scopedF scopedA) (by settle performs)⟩
  | typeLam b body =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨b', writtenB, rfl⟩ := written
    obtain ⟨scopedB, settleB, inferB⟩ := body writtenB constants
    exact ⟨by scoped, by settle performs,
      .clause 8 scope.length (by decide) (fun _ => b') (by rfl)
        (one scopedB) (by settle performs)⟩
  | typeAll b body =>
    simp [writeTerm, Option.bind_eq_some_iff] at written
    obtain ⟨b', writtenB, rfl⟩ := written
    obtain ⟨scopedB, settleB, inferB⟩ := body writtenB constants
    exact ⟨by scoped, by settle performs,
      .clause 9 scope.length (by decide) (fun _ => b') (by rfl)
        (one scopedB) (by settle performs)⟩

/-- **The clauses answer every question about a proof**: a run leaves an expression over the operations, the
formers of types and terms, and the constants of the proof. -/
theorem proof_settles {proof : Pf} {scope : List Kind} {e : Pattern} (written : writeProof scope proof = some e)
    (performs : ∀ name ∈ performing, name ∈ names) (constants : ∀ name ∈ proofConstants proof, name ∈ names) :
    e.isWellScopedAt scope.length = true ∧ Settles names (.apply "prove" [e]) := by
  induction proof generalizing scope e with
  | hyp index =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨position, found, rfl⟩ := written
    have inside := place_lt found
    exact ⟨by scoped,
      .clause 10 scope.length (by decide) (fun _ => .bvar position) (by rfl)
        (one (decide_eq_true inside)) (by settle performs)⟩
  | known h =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, _⟩ := nullary_name named
    have constant : Settles names (.apply h []) :=
      .apply (constants _ (by simp [proofConstants])) (List.forall_mem_nil _)
    exact ⟨rfl,
      .clause 11 scope.length (by decide) (fun _ => .apply h []) (by rfl)
        (one rfl) (by settle performs)⟩
  | gpa h =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨_, named, rfl⟩ := written
    obtain ⟨rfl, _⟩ := nullary_name named
    have constant : Settles names (.apply h []) :=
      .apply (constants _ (by simp [proofConstants])) (List.forall_mem_nil _)
    exact ⟨rfl,
      .clause 12 scope.length (by decide) (fun _ => .apply h []) (by rfl)
        (one rfl) (by settle performs)⟩
  | termApp p x function =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨p', writtenP, x', writtenX, rfl⟩ := written
    simp only [proofConstants, List.mem_append] at constants
    obtain ⟨scopedP, proveP⟩ := function writtenP fun name member => constants name (.inl member)
    obtain ⟨scopedX, settleX, inferX⟩ :=
      term_settles writtenX performs fun name member => constants name (.inr member)
    exact ⟨by scoped,
      .clause 13 scope.length (by decide) (fun | "p" => p' | _ => x') (by rfl)
        (two scopedP scopedX) (by settle performs)⟩
  | proofApp p q first second =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨p', writtenP, q', writtenQ, rfl⟩ := written
    simp only [proofConstants, List.mem_append] at constants
    obtain ⟨scopedP, proveP⟩ := first writtenP fun name member => constants name (.inl member)
    obtain ⟨scopedQ, proveQ⟩ := second writtenQ fun name member => constants name (.inr member)
    exact ⟨by scoped,
      .clause 14 scope.length (by decide) (fun | "p" => p' | _ => q') (by rfl)
        (two scopedP scopedQ) (by settle performs)⟩
  | proofLam t p body =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨t', writtenT, p', writtenP, rfl⟩ := written
    simp only [proofConstants, List.mem_append] at constants
    obtain ⟨scopedT, settleT, inferT⟩ :=
      term_settles writtenT performs fun name member => constants name (.inl member)
    obtain ⟨scopedP, proveP⟩ := body writtenP fun name member => constants name (.inr member)
    exact ⟨by scoped,
      .clause 15 scope.length (by decide) (fun | "t" => t' | _ => p') (by rfl)
        (two scopedT scopedP) (by settle performs)⟩
  | termLam a p body =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨a', writtenA, p', writtenP, rfl⟩ := written
    simp only [proofConstants, List.mem_append] at constants
    obtain ⟨scopedA, settleA⟩ := type_settles writtenA performs fun name member => constants name (.inl member)
    obtain ⟨scopedP, proveP⟩ := body writtenP fun name member => constants name (.inr member)
    exact ⟨by scoped,
      .clause 16 scope.length (by decide) (fun | "a" => a' | _ => p') (by rfl)
        (two scopedA scopedP) (by settle performs)⟩
  | typeApp p a function =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨p', writtenP, a', writtenA, rfl⟩ := written
    simp only [proofConstants, List.mem_append] at constants
    obtain ⟨scopedP, proveP⟩ := function writtenP fun name member => constants name (.inl member)
    obtain ⟨scopedA, settleA⟩ := type_settles writtenA performs fun name member => constants name (.inr member)
    exact ⟨by scoped,
      .clause 17 scope.length (by decide) (fun | "p" => p' | _ => a') (by rfl)
        (two scopedP scopedA) (by settle performs)⟩
  | typeLam p body =>
    simp [writeProof, Option.bind_eq_some_iff] at written
    obtain ⟨p', writtenP, rfl⟩ := written
    obtain ⟨scopedP, proveP⟩ := body writtenP constants
    exact ⟨by scoped,
      .clause 18 scope.length (by decide) (fun _ => p') (by rfl)
        (one scopedP) (by settle performs)⟩

/-- **Every question about a proof has a run to its end.** -/
theorem run_exists {proof : Pf} {scope : List Kind} {e : Pattern} (written : writeProof scope proof = some e) :
    ∃ answered, Run (performing ++ proofConstants proof) (.apply "prove" [e]) answered :=
  (proof_settles written (fun _ => List.mem_append_left _) fun _ => List.mem_append_right _).2

theorem clauses_run : definition.rewrites.all runs = true := by decide +kernel

section Runtime

variable {environment : Environment} {fuel : Nat} {B : Type} {runtime : FiniteModel B}
  {relation bound : Value → B → Prop} {reported : B → Tm → Prop}

/-- **What a runtime computes from a run is what the verified checker infers.** Take a closed proof and any
run of the clauses on it. The runtime performs the operations that are left, and these correspond to those of
the host; it has no meaning for the questions and the proof formers. It then reports the proposition that the
checker infers for the proof, and nothing when the checker refuses the proof or when a side condition fails. -/
theorem runtime_run {proof : Pf} {e answered : Pattern} (written : writeProof [] proof = some e)
    (run : Run names (.apply "prove" [e]) answered)
    (corresponds : Corresponds relation bound (host environment fuel) runtime names)
    (agree : ∀ x y, relation x y → ∀ p, x.states ⟨⟨0, [], []⟩, p⟩ ↔ reported y p) (p : Tm) :
    reported (value runtime answered) p ↔
      sideConditions 0 proof = true ∧ inferProof environment fuel 0 [] [] proof = some p := by
  have related := corresponds.run (host_satisfies environment fuel) clauses_run (fun _ _ _ _ _ => rfl) run.steps
    run.plain run.performed
  have read := proof_written (environment := environment) (fuel := fuel)
    (valuation := stateValuation (host environment fuel)) (Γ := ⟨0, [], []⟩) written fun kind => by cases kind <;> rfl
  refine (agree _ _ related p).symm.trans ?_
  change Value.proved? (eval _ _ [] e) _ = some p ↔ _
  rw [show ([] : List Value) = MegalodonProofs.entries [] from rfl, read]
  simp [proposition?, infers]

/-- **So the runtime is a kernel for the logic**: what it reports from runs on closed proofs is exactly what
the rules derive in the empty context. -/
theorem runtime_kernel (apart : Apart environment)
    (corresponds : ∀ proof,
      Corresponds relation bound (host environment fuel) runtime (performing ++ proofConstants proof))
    (agree : ∀ x y, relation x y → ∀ p, x.states ⟨⟨0, [], []⟩, p⟩ ↔ reported y p) (p : Tm) :
    (∃ proof e answered, writeProof [] proof = some e ∧
        Run (performing ++ proofConstants proof) (.apply "prove" [e]) answered ∧
        reported (value runtime answered) p) ↔
      Derives (Rule environment fuel) ⟨⟨0, [], []⟩, p⟩ := by
  have accepts : ∀ proof, proposition? environment fuel proof ⟨0, [], []⟩ = some p ↔
      sideConditions 0 proof = true ∧ inferProof environment fuel 0 [] [] proof = some p := fun proof => by
    simp [proposition?, infers]
  rw [derives_iff_proposition]
  constructor
  · rintro ⟨proof, e, answered, written, run, report⟩
    exact ⟨proof, (accepts proof).mpr ((runtime_run written run (corresponds proof) agree p).mp report)⟩
  · rintro ⟨proof, accepted⟩
    obtain ⟨e, written⟩ := writeProof_total apart accepted (scope := []) fun kind => by cases kind <;> rfl
    obtain ⟨answered, run⟩ := run_exists written
    exact ⟨proof, e, answered, written, run,
      (runtime_run written run (corresponds proof) agree p).mpr ((accepts proof).mp accepted)⟩

end Runtime

end Runs

/-! ## Every derivable proposition is a proposition of its context

The type of a term is kept by substitution and by computation, because the polymorphic parts of a term are closed. -/

/-! Shifts and substitutions in types. -/

theorem shift_shift (a : Tp) (c n k m : Nat) :
    Tp.shift (c + n) m (Tp.shift c (n + k) a) = Tp.shift c (n + k + m) a := by
  induction a generalizing c with
  | var i =>
    by_cases below : i < c
    · simp [Tp.shift, below, show i < c + n by omega]
    · simp only [Tp.shift, below, show ¬ i + (n + k) < c + n by omega, ↓reduceIte, Tp.var.injEq]
      omega
  | prop | base => rfl
  | arr _ _ one two => simp only [Tp.shift, one, two]
  | all _ ih => simp only [Tp.shift, show c + n + 1 = c + 1 + n by omega, ih]

/-- A substitution for a variable that a shift has added undoes the shift by one. -/
theorem instantiateAt_shift (a r : Tp) (c j k : Nat) :
    Tp.instantiateAt (c + j) r (Tp.shift c (j + k + 1) a) = Tp.shift c (j + k) a := by
  induction a generalizing c with
  | var i =>
    by_cases below : i < c
    · simp [Tp.shift, Tp.instantiateAt, below, show i < c + j by omega]
    · simp only [Tp.shift, Tp.instantiateAt, below, ↓reduceIte, show ¬ i + (j + k + 1) < c + j by omega,
        show ¬ i + (j + k + 1) = c + j by omega, Tp.var.injEq]
      omega
  | prop | base => rfl
  | arr _ _ one two => simp only [Tp.shift, Tp.instantiateAt, one, two]
  | all _ ih => simp only [Tp.shift, Tp.instantiateAt, show c + j + 1 = c + 1 + j by omega, ih]

/-- A substitution commutes with a shift inside its variable. -/
theorem instantiateAt_shift_inside (a r : Tp) (c j k : Nat) :
    Tp.instantiateAt (c + j + k) r (Tp.shift c j a) = Tp.shift c j (Tp.instantiateAt (c + k) r a) := by
  induction a generalizing c with
  | var i =>
    by_cases below : i < c
    · simp [Tp.shift, Tp.instantiateAt, below, show i < c + j + k by omega, show i < c + k by omega]
    · by_cases before : i < c + k
      · simp [Tp.shift, Tp.instantiateAt, below, before, show i + j < c + j + k by omega]
      · by_cases here : i = c + k
        · subst here
          have moved := shift_shift r 0 c k j
          simp only [Nat.zero_add] at moved
          simp only [Tp.shift, Tp.instantiateAt, below, Nat.lt_irrefl, ↓reduceIte,
            show c + k + j = c + j + k by omega, moved]
        · simp only [Tp.shift, Tp.instantiateAt, below, before, here, ↓reduceIte,
            show ¬ i + j < c + j + k by omega, show ¬ i + j = c + j + k by omega, show ¬ i - 1 < c by omega,
            Tp.var.injEq]
          omega
  | prop | base => rfl
  | arr _ _ one two => simp only [Tp.shift, Tp.instantiateAt, one, two]
  | all _ ih => simp only [Tp.shift, Tp.instantiateAt, show c + j + k + 1 = c + 1 + j + k by omega,
      show c + k + 1 = c + 1 + k by omega, ih]

/-- Two substitutions commute. -/
theorem instantiateAt_instantiateAt (a b r : Tp) (j k : Nat) :
    Tp.instantiateAt (j + k) r (Tp.instantiateAt j a b) =
      Tp.instantiateAt j (Tp.instantiateAt k r a) (Tp.instantiateAt (j + k + 1) r b) := by
  induction b generalizing j with
  | var i =>
    rcases Nat.lt_trichotomy i j with below | rfl | above
    · simp [Tp.instantiateAt, below, show i < j + k by omega, show i < j + k + 1 by omega]
    · have moved := instantiateAt_shift_inside a r 0 i k
      simp only [Nat.zero_add] at moved
      simp only [Tp.instantiateAt, Nat.lt_irrefl, ↓reduceIte, show i < i + k + 1 by omega, moved]
    · rcases Nat.lt_trichotomy i (j + k + 1) with before | rfl | after
      · simp [Tp.instantiateAt, show ¬ i < j by omega, show i ≠ j by omega, before, show i - 1 < j + k by omega]
      · have moved := instantiateAt_shift r (Tp.instantiateAt k r a) 0 j k
        simp only [Nat.zero_add] at moved
        simp only [Tp.instantiateAt, Nat.lt_irrefl, ↓reduceIte, show ¬ j + k + 1 < j by omega,
          show ¬ j + k + 1 = j by omega, Nat.add_sub_cancel, moved]
      · simp only [Tp.instantiateAt, ↓reduceIte, show ¬ i < j by omega, show ¬ i = j by omega,
          show ¬ i < j + k + 1 by omega, show ¬ i = j + k + 1 by omega, show ¬ i - 1 < j + k by omega,
          show ¬ i - 1 = j + k by omega, show ¬ i - 1 < j by omega, show ¬ i - 1 = j by omega]
  | prop | base => rfl
  | arr _ _ one two => simp only [Tp.instantiateAt, one, two]
  | all _ ih => simp only [Tp.instantiateAt, show j + k + 1 = j + 1 + k by omega, ih]

/-- A substitution leaves a formed type alone when its variable is outside the scope. -/
theorem instantiateAt_formed {a : Tp} {n k : Nat} (formed : a.polyWellFormed n = true) (le : n ≤ k) (r : Tp) :
    Tp.instantiateAt k r a = a := by
  induction a generalizing n k with
  | all _ ih => simp only [Tp.instantiateAt, ih (n := n + 1) formed (Nat.succ_le_succ le)]
  | var | prop | base | arr => exact Tp.instantiateAt_eq_of_plain (bound := n) _ r formed le

/-- Dropping an unused variable is a substitution for it. -/
theorem typeDrop_instantiate {a b : Tp} {k : Nat} (dropped : Tp.dropAt? k a = some b) (r : Tp) :
    Tp.instantiateAt k r a = b := by
  induction a generalizing k b with
  | var i =>
    simp only [Tp.dropAt?] at dropped
    split at dropped
    · rename_i inside
      cases dropped
      simp [Tp.instantiateAt, inside]
    · rename_i outside
      split at dropped
      · cases dropped
      · rename_i other
        cases dropped
        simp [Tp.instantiateAt, outside, other]
  | prop | base => cases dropped; rfl
  | arr _ _ one two =>
    simp [Tp.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    simp only [Tp.instantiateAt, one first, two second]
  | all _ ih =>
    simp [Tp.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, inner, rfl⟩ := dropped
    simp only [Tp.instantiateAt, ih inner]

theorem drop_typeInstantiate {t s : Tm} {k : Nat} (dropped : Tm.typeDropAt? k t = some s) (r : Tp) :
    Tm.typeInstantiateAt k r t = s := by
  induction t generalizing k s with
  | db | named | prim => cases dropped; rfl
  | app _ _ one two | imp _ _ one two =>
    simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    simp only [Tm.typeInstantiateAt, one first, two second]
  | lam _ _ ih | all _ _ ih =>
    simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    simp only [Tm.typeInstantiateAt, typeDrop_instantiate first, ih second]
  | typeApp _ _ ih =>
    simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    simp only [Tm.typeInstantiateAt, ih first, typeDrop_instantiate second]
  | typeLam _ ih | typeAll _ ih =>
    simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, inner, rfl⟩ := dropped
    simp only [Tm.typeInstantiateAt, ih inner]

/-- When two substitutions for a variable agree on a type, the variable does not occur in it. Then the substitution of
this variable for the one before it only closes the gap. -/
theorem instantiateAt_unused {a : Tp} {j d : Nat}
    (agree : Tp.instantiateAt (j + 1) .prop a = Tp.instantiateAt (j + 1) (.var d) a) :
    Tp.instantiateAt j (.var 0) a = Tp.instantiateAt (j + 1) .prop a := by
  induction a generalizing j with
  | var i =>
    rcases Nat.lt_trichotomy i (j + 1) with below | rfl | above
    · by_cases here : i = j
      · subst here
        simp [Tp.instantiateAt, Tp.shift]
      · simp [Tp.instantiateAt, below, show i < j by omega]
    · simp [Tp.instantiateAt, Tp.shift] at agree
    · simp [Tp.instantiateAt, show ¬ i < j by omega, show ¬ i = j by omega, show ¬ i < j + 1 by omega,
        show ¬ i = j + 1 by omega]
  | prop | base => rfl
  | arr _ _ one two =>
    simp only [Tp.instantiateAt, Tp.arr.injEq] at agree ⊢
    exact ⟨one agree.1, two agree.2⟩
  | all _ ih =>
    simp only [Tp.instantiateAt, Tp.all.injEq] at agree ⊢
    exact ih agree

/-- **The typing of terms whose polymorphic parts are closed.** In a scope of `d` type variables and term variables
of the types `Γ`, a term has a type. A term that is applied to a type, or abstracted over one, is typed without term
variables. -/
inductive Typed (environment : Environment) : Nat → List Tp → Tm → Tp → Prop where
  | db {d : Nat} {Γ : List Tp} {i : Nat} {a : Tp} : Γ[i]? = some a → Typed environment d Γ (.db i) a
  | prim {d : Nat} {Γ : List Tp} {i : Nat} {a : Tp} : environment.primitives[i]? = some a →
      Typed environment d Γ (.prim i) a
  | named {d : Nat} {Γ : List Tp} {h : Name} {declaration : TermDecl} :
      environment.lookupTerm? h = some declaration → Typed environment d Γ (.named h) declaration.type
  | app {d : Nat} {Γ : List Tp} {f x : Tm} {a b : Tp} : Typed environment d Γ f (.arr a b) →
      Typed environment d Γ x a → Typed environment d Γ (.app f x) b
  | lam {d : Nat} {Γ : List Tp} {t : Tm} {a b : Tp} : a.plainWellFormed d = true →
      Typed environment d (a :: Γ) t b → Typed environment d Γ (.lam a t) (.arr a b)
  | imp {d : Nat} {Γ : List Tp} {p q : Tm} : Typed environment d Γ p .prop → Typed environment d Γ q .prop →
      Typed environment d Γ (.imp p q) .prop
  | all {d : Nat} {Γ : List Tp} {p : Tm} {a : Tp} : a.plainWellFormed d = true →
      Typed environment d (a :: Γ) p .prop → Typed environment d Γ (.all a p) .prop
  | typeApp {d : Nat} {Γ : List Tp} {f : Tm} {a b : Tp} : a.plainWellFormed d = true →
      Typed environment d [] f (.all b) → Typed environment d Γ (.typeApp f a) (Tp.instantiate a b)
  | typeLam {d : Nat} {Γ : List Tp} {t : Tm} {b : Tp} : Typed environment (d + 1) [] t b →
      Typed environment d Γ (.typeLam t) (.all b)

/-- The types that an environment declares are closed, and its definitions have them. -/
structure Declared (environment : Environment) : Prop where
  primitives : ∀ (i : Nat) (a : Tp), environment.primitives[i]? = some a → a.polyWellFormed 0 = true
  types : ∀ (h : Name) (declaration : TermDecl), environment.lookupTerm? h = some declaration →
    declaration.type.polyWellFormed 0 = true
  definitions : ∀ (h : Name) (declaration : TermDecl) (t : Tm), environment.lookupTerm? h = some declaration →
    declaration.definition = some t → Typed environment 0 [] t declaration.type

namespace Typed

variable {environment : Environment} {d : Nat} {Γ Δ : List Tp} {t : Tm} {a b : Tp}

theorem inScope (typed : Typed environment d Γ t a) : Scoped Γ.length t := by
  induction typed with
  | db found => exact (List.getElem?_eq_some_iff.mp found).1
  | prim | named => trivial
  | app _ _ one two | imp _ _ one two => exact ⟨one, two⟩
  | lam _ _ ih | all _ _ ih => exact ih
  | typeApp _ _ ih | typeLam _ ih => exact SourceScopeInvariant.scoped_mono ih (Nat.zero_le _)

theorem closedParts (typed : Typed environment d Γ t a) : Protected t := by
  induction typed with
  | db | prim | named => trivial
  | app _ _ one two | imp _ _ one two => exact ⟨one, two⟩
  | lam _ _ ih | all _ _ ih => exact ih
  | typeApp _ inner ih => exact ⟨inner.inScope, ih⟩
  | typeLam inner ih => exact ⟨inner.inScope, ih⟩

/-- The checker infers this type, whatever further variables there are outside. -/
theorem infer (typed : Typed environment d Γ t a) (more : List Tp) :
    inferTerm environment d (Γ ++ more) t = some a := by
  induction typed generalizing more with
  | db found => simpa [inferTerm, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1] using found
  | prim found => exact found
  | named found => simp [inferTerm, found]
  | app _ _ one two | imp _ _ one two => simp [inferTerm, one, two]
  | lam plain _ ih | all plain _ ih =>
    have inner := ih more
    simp only [List.cons_append] at inner
    simp [inferTerm, plain, inner]
  | typeApp plain _ ih =>
    simp only [List.nil_append] at ih
    simp [inferTerm, plain, ih]
  | typeLam _ ih =>
    simp only [List.nil_append] at ih
    simp [inferTerm, ih]

theorem unique (one : Typed environment d Γ t a) (two : Typed environment d Γ t b) : a = b :=
  Option.some.inj ((one.infer []).symm.trans (two.infer []))

/-- A term keeps its type when there are more variables outside. -/
theorem extend (typed : Typed environment d Γ t a) {e : Nat} (le : d ≤ e) (more : List Tp) :
    Typed environment e (Γ ++ more) t a := by
  induction typed generalizing e more with
  | db found => exact .db (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1])
  | prim found => exact .prim found
  | named found => exact .named found
  | app _ _ one two => exact .app (one le more) (two le more)
  | imp _ _ one two => exact .imp (one le more) (two le more)
  | lam plain _ ih => exact .lam (Tp.plainWellFormed_mono plain le) (ih le more)
  | all plain _ ih => exact .all (Tp.plainWellFormed_mono plain le) (ih le more)
  | typeApp plain _ ih => exact .typeApp (Tp.plainWellFormed_mono plain le) (ih le [])
  | typeLam _ ih => exact .typeLam (ih (Nat.succ_le_succ le) [])

/-- A term has its type without the variables that are out of its scope. -/
theorem restrict {more : List Tp} (typed : Typed environment d (Γ ++ more) t a) (inside : Scoped Γ.length t) :
    Typed environment d Γ t a := by
  generalize same : Γ ++ more = scope at typed
  induction typed generalizing Γ with
  | db found =>
    subst same
    exact .db (by rwa [List.getElem?_append_left inside] at found)
  | prim found => exact .prim found
  | named found => exact .named found
  | app _ _ one two => exact .app (one inside.1 same) (two inside.2 same)
  | imp _ _ one two => exact .imp (one inside.1 same) (two inside.2 same)
  | lam plain _ ih => exact .lam plain (ih (Γ := _ :: Γ) inside (by simp [same]))
  | all plain _ ih => exact .all plain (ih (Γ := _ :: Γ) inside (by simp [same]))
  | typeApp plain inner _ => exact .typeApp plain inner
  | typeLam inner _ => exact .typeLam inner

theorem shift {more : List Tp} (typed : Typed environment d (Δ ++ Γ) t a) :
    Typed environment d (Δ ++ (more ++ Γ)) (Tm.shift Δ.length more.length t) a := by
  generalize same : Δ ++ Γ = scope at typed
  induction typed generalizing Δ with
  | db found =>
    subst same
    simp only [Tm.shift]
    split
    · rename_i inside
      exact .db (by rw [List.getElem?_append_left inside] at found ⊢; exact found)
    · rename_i outside
      refine .db ?_
      rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at found
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← found]
      congr 1
      omega
  | prim found => exact .prim found
  | named found => exact .named found
  | app _ _ one two => exact .app (one same) (two same)
  | imp _ _ one two => exact .imp (one same) (two same)
  | lam plain _ ih => exact .lam plain (ih (Δ := _ :: Δ) (by simp [same]))
  | all plain _ ih => exact .all plain (ih (Δ := _ :: Δ) (by simp [same]))
  | typeApp plain inner _ =>
    simp only [Tm.shift, SourceScopeInvariant.shift_eq inner.inScope Δ.length more.length (Nat.zero_le _)]
    exact .typeApp plain inner
  | typeLam inner _ =>
    simp only [Tm.shift, SourceScopeInvariant.shift_eq inner.inScope Δ.length more.length (Nat.zero_le _)]
    exact .typeLam inner

/-- **Substitution keeps the type.** -/
theorem instantiate {r : Tm} (inserted : Typed environment d Γ r b) (typed : Typed environment d (Δ ++ b :: Γ) t a) :
    Typed environment d (Δ ++ Γ) (Tm.instantiateAt Δ.length r t) a := by
  generalize same : Δ ++ b :: Γ = scope at typed
  induction typed generalizing Δ with
  | db found =>
    subst same
    simp only [Tm.instantiateAt]
    split
    · rename_i inside
      exact .db (by rw [List.getElem?_append_left inside] at found ⊢; exact found)
    · rename_i outside
      split
      · rename_i here
        subst here
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at found
        cases found
        exact shift (Δ := []) inserted
      · rename_i i _ other
        refine .db ?_
        rw [List.getElem?_append_right (Nat.le_of_not_lt outside),
          show i - Δ.length = i - 1 - Δ.length + 1 by omega, List.getElem?_cons_succ] at found
        rwa [List.getElem?_append_right (by omega)]
  | prim found => exact .prim found
  | named found => exact .named found
  | app _ _ one two => exact .app (one inserted same) (two inserted same)
  | imp _ _ one two => exact .imp (one inserted same) (two inserted same)
  | lam plain _ ih => exact .lam plain (ih inserted (Δ := _ :: Δ) (by simp [same]))
  | all plain _ ih => exact .all plain (ih inserted (Δ := _ :: Δ) (by simp [same]))
  | typeApp plain inner _ =>
    simp only [Tm.instantiateAt, SourceScopeInvariant.instantiate_eq inner.inScope Δ.length r (Nat.zero_le _)]
    exact .typeApp plain inner
  | typeLam inner _ =>
    simp only [Tm.instantiateAt,
      SourceScopeInvariant.instantiate_eq inner.inScope Δ.length (Tm.typeShift 0 1 r) (Nat.zero_le _)]
    exact .typeLam inner

theorem drop {s : Tm} (typed : Typed environment d (Δ ++ b :: Γ) t a) (dropped : Tm.dropAt? Δ.length t = some s) :
    Typed environment d (Δ ++ Γ) s a := by
  generalize same : Δ ++ b :: Γ = scope at typed
  induction typed generalizing Δ s with
  | db found =>
    subst same
    simp only [Tm.dropAt?] at dropped
    split at dropped
    · rename_i inside
      cases dropped
      exact .db (by rw [List.getElem?_append_left inside] at found ⊢; exact found)
    · rename_i outside
      split at dropped
      · cases dropped
      · rename_i i _ other
        cases dropped
        refine .db ?_
        rw [List.getElem?_append_right (Nat.le_of_not_lt outside),
          show i - Δ.length = i - 1 - Δ.length + 1 by omega, List.getElem?_cons_succ] at found
        rwa [List.getElem?_append_right (by omega)]
  | prim found => cases dropped; exact .prim found
  | named found => cases dropped; exact .named found
  | app _ _ one two =>
    simp [Tm.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    exact .app (one first same) (two second same)
  | imp _ _ one two =>
    simp [Tm.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, first, _, second, rfl⟩ := dropped
    exact .imp (one first same) (two second same)
  | lam plain _ ih =>
    simp [Tm.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, inner, rfl⟩ := dropped
    exact .lam plain (ih (Δ := _ :: Δ) inner (by simp [same]))
  | all plain _ ih =>
    simp [Tm.dropAt?, Option.bind_eq_some_iff] at dropped
    obtain ⟨_, inner, rfl⟩ := dropped
    exact .all plain (ih (Δ := _ :: Δ) inner (by simp [same]))
  | typeApp plain inner _ =>
    simp [Tm.dropAt?, SourceScopeInvariant.drop_eq inner.inScope Δ.length (Nat.zero_le _)] at dropped
    subst dropped
    exact .typeApp plain inner
  | typeLam inner _ =>
    simp [Tm.dropAt?, SourceScopeInvariant.drop_eq inner.inScope Δ.length (Nat.zero_le _)] at dropped
    subst dropped
    exact .typeLam inner

/-- **A plain type may be put for a type variable.** -/
theorem typeInstantiate (declared : Declared environment) (typed : Typed environment (d + 1) Γ t a) {r : Tp} {k : Nat}
    (plain : r.plainWellFormed (d - k) = true) (le : k ≤ d) :
    Typed environment d (Γ.map (Tp.instantiateAt k r)) (Tm.typeInstantiateAt k r t) (Tp.instantiateAt k r a) := by
  generalize same : d + 1 = e at typed
  induction typed generalizing d k with
  | db found => exact .db (by simp [found])
  | prim found =>
    rw [instantiateAt_formed (declared.primitives _ _ found) (Nat.zero_le k)]
    exact .prim found
  | named found =>
    rw [instantiateAt_formed (declared.types _ _ found) (Nat.zero_le k)]
    exact .named found
  | app _ _ one two => exact .app (one plain le same) (two plain le same)
  | imp _ _ one two => exact .imp (one plain le same) (two plain le same)
  | lam formed _ ih =>
    subst same
    exact .lam (Tp.plainWellFormed_instantiateAt formed plain le) (ih plain le rfl)
  | all formed _ ih =>
    subst same
    exact .all (Tp.plainWellFormed_instantiateAt formed plain le) (ih plain le rfl)
  | @typeApp _ _ _ c b formed _ ih =>
    subst same
    have moved := instantiateAt_instantiateAt c b r 0 k
    simp only [Nat.zero_add] at moved
    rw [Tp.instantiate, moved]
    exact .typeApp (Tp.plainWellFormed_instantiateAt formed plain le) (ih plain le rfl)
  | typeLam _ ih =>
    subst same
    exact .typeLam (ih (d := d + 1) (k := k + 1) (by rwa [Nat.add_sub_add_right]) (Nat.succ_le_succ le) rfl)

/-- The abstraction over an argument type of a term that does not mention it is the term. Its type does not mention
the variable either: two substitutions for the variable give one term, and a term has one type. -/
theorem typeDrop (declared : Declared environment) {s : Tm} (typed : Typed environment (d + 1) [] t (.all b))
    (dropped : Tm.typeDropAt? 0 t = some s) : Typed environment d [] s (.all (Tp.instantiate (.var 0) b)) := by
  have one := typed.typeInstantiate declared (r := .prop) (k := 0) rfl (Nat.zero_le d)
  have two := (typed.extend (Nat.le_succ _) []).typeInstantiate declared (r := .var d) (k := 0)
    (by simp [Tp.plainWellFormed]) (Nat.zero_le _)
  rw [drop_typeInstantiate dropped] at one two
  have agree := (one.extend (Nat.le_succ d) []).unique two
  simp only [Tp.instantiateAt, Tp.all.injEq] at agree one
  rw [Tp.instantiate, instantiateAt_unused agree]
  exact one

/-- **A pass of the normalizer keeps the type.** -/
theorem pass (declared : Declared environment) (typed : Typed environment d Γ t a) :
    Typed environment d Γ (Tm.normalizeOne t).1 a := by
  induction typed with
  | db found => exact .db found
  | prim found => exact .prim found
  | named found => exact .named found
  | @app d Γ f x a b _ _ one two =>
    cases first : Tm.normalizeOne f with
    | mk f' stable =>
      cases second : Tm.normalizeOne x with
      | mk x' stable' =>
        simp only [first, second] at one two
        cases f' <;> simp only [Tm.normalizeOne, first, second]
        case lam c body =>
          cases one with
          | lam _ inner => exact instantiate (Δ := []) two inner
        all_goals exact .app one two
  | imp _ _ one two => exact .imp one two
  | all plain _ ih => exact .all plain ih
  | @lam d Γ t a b plain _ ih =>
    cases inner : Tm.normalizeOne t with
    | mk t' stable =>
      simp only [inner] at ih
      simp only [Tm.normalizeOne, inner]
      split
      · split
        · rename_i dropped
          cases ih with
          | app function argument =>
            cases argument with
            | db found =>
              cases found
              exact drop (Δ := []) function dropped
        · exact .lam plain ih
      · exact .lam plain ih
  | @typeApp d Γ f a b plain _ ih =>
    cases inner : Tm.normalizeOne f with
    | mk f' stable =>
      simp only [inner] at ih
      cases f' <;> simp only [Tm.normalizeOne, inner]
      case typeLam body =>
        cases ih with
        | typeLam body => exact (body.typeInstantiate declared (k := 0) plain (Nat.zero_le _)).extend (Nat.le_refl _) Γ
      all_goals exact .typeApp plain ih
  | @typeLam d Γ t b _ ih =>
    cases inner : Tm.normalizeOne t with
    | mk t' stable =>
      simp only [inner] at ih
      simp only [Tm.normalizeOne, inner]
      split
      · split
        · rename_i dropped
          cases ih with
          | typeApp _ function => exact (function.typeDrop declared dropped).extend (Nat.le_refl _) Γ
        · exact .typeLam ih
      · exact .typeLam ih

/-- The checker infers the types of this typing only, for a term whose polymorphic parts are closed. -/
theorem ofInfer (closed : Protected t) (typed : inferTerm environment d Γ t = some a) : Typed environment d Γ t a := by
  induction t generalizing d Γ a with
  | db => exact .db typed
  | prim => exact .prim typed
  | named h =>
    simp only [inferTerm, Option.map_eq_some_iff] at typed
    obtain ⟨_, found, rfl⟩ := typed
    exact .named found
  | app f x one two =>
    simp only [inferTerm] at typed
    cases first : inferTerm environment d Γ f with
    | none => simp [first] at typed
    | some type =>
      cases type with
      | arr c b =>
        cases second : inferTerm environment d Γ x with
        | none => simp [first, second] at typed
        | some actual =>
          simp [first, second] at typed
          obtain ⟨rfl, rfl⟩ := typed
          exact .app (one closed.1 first) (two closed.2 second)
      | _ => simp [first] at typed
  | lam c b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨plain, _, inner, rfl⟩ := typed
    exact .lam plain (ih closed inner)
  | all c b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨plain, inner, rfl⟩ := typed
    exact .all plain (ih closed inner)
  | imp p q one two =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨first, second, rfl⟩ := typed
    exact .imp (one closed.1 first) (two closed.2 second)
  | typeApp f c ih =>
    simp only [inferTerm] at typed
    split at typed
    · cases typed
    · rename_i plain
      obtain ⟨_, inner, typed⟩ := Option.bind_eq_some_iff.mp typed
      split at typed
      · exact Option.some.inj typed ▸ .typeApp (by simpa using plain) ((ih closed.2 inner).restrict (Γ := []) closed.1)
      · cases typed
  | typeLam b ih =>
    simp [inferTerm, Option.bind_eq_some_iff] at typed
    obtain ⟨_, inner, rfl⟩ := typed
    exact .typeLam ((ih closed.2 inner).restrict (Γ := []) closed.1)
  | typeAll => cases typed

/-- **Unfolding definitions keeps the type.** -/
theorem unfolded (declared : Declared environment) : ∀ (fuel : Nat) {t s : Tm} {d : Nat} {Γ : List Tp} {a : Tp},
    Typed environment d Γ t a → deltaNormalize environment fuel t = some s → Typed environment d Γ s a
  | fuel, .named h, s, d, Γ, _, .named (declaration := declaration) found, unfolds => by
    rcases declaration with ⟨stored, type, definition⟩
    cases definition with
    | none =>
      cases fuel <;> simp only [deltaNormalize, found, Option.some.injEq] at unfolds <;> subst s <;>
        exact .named found
    | some t =>
      cases fuel with
      | zero => simp [deltaNormalize, found] at unfolds
      | succ fuel =>
        have unfolds : deltaNormalize environment fuel t = some s := by simpa [deltaNormalize, found] using unfolds
        exact (unfolded declared fuel (declared.definitions _ _ _ found rfl) unfolds).extend (Nat.zero_le d) Γ
  | fuel, .app _ _, s, _, _, _, .app one two, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, first, _, second, rfl⟩ := unfolds
    exact .app (unfolded declared fuel one first) (unfolded declared fuel two second)
  | fuel, .imp _ _, s, _, _, _, .imp one two, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, first, _, second, rfl⟩ := unfolds
    exact .imp (unfolded declared fuel one first) (unfolded declared fuel two second)
  | fuel, .lam _ _, s, _, _, _, .lam plain typed, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .lam plain (unfolded declared fuel typed inner)
  | fuel, .all _ _, s, _, _, _, .all plain typed, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .all plain (unfolded declared fuel typed inner)
  | fuel, .typeApp _ _, s, _, _, _, .typeApp plain typed, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .typeApp plain (unfolded declared fuel typed inner)
  | fuel, .typeLam _, s, _, _, _, .typeLam typed, unfolds => by
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .typeLam (unfolded declared fuel typed inner)
  | fuel, .db _, s, _, _, _, .db found, unfolds => by
    cases fuel <;> simp only [deltaNormalize, Option.some.injEq] at unfolds <;> subst s <;> exact .db found
  | fuel, .prim _, s, _, _, _, .prim found, unfolds => by
    cases fuel <;> simp only [deltaNormalize, Option.some.injEq] at unfolds <;> subst s <;> exact .prim found
termination_by fuel t => (fuel, sizeOf t)

end Typed

/-- What a pass of the normalizer keeps, its iteration keeps. -/
theorem normalize_keeps {P : Tm → Prop} (pass : ∀ t, P t → P (Tm.normalizeOne t).1) {fuel : Nat} {t s : Tm}
    (start : P t) (normal : Tm.normalize fuel t = some s) : P s := by
  induction fuel generalizing t with
  | zero =>
    simp only [Tm.normalize] at normal
    split at normal
    · exact Option.some.inj normal ▸ pass t start
    · cases normal
  | succ fuel ih =>
    simp only [Tm.normalize] at normal
    split at normal
    · exact Option.some.inj normal ▸ pass t start
    · exact ih (pass t start) normal

theorem Typed.normalized {environment : Environment} (declared : Declared environment) {fuel d : Nat} {Γ : List Tp}
    {t s : Tm} {a : Tp} (typed : Typed environment d Γ t a) (normal : normalize environment fuel t = some s) :
    Typed environment d Γ s a := by
  obtain ⟨_, unfolds, normal⟩ := Option.bind_eq_some_iff.mp normal
  exact normalize_keeps (P := fun t => Typed environment d Γ t a) (fun _ typed => typed.pass declared)
    (typed.unfolded declared fuel unfolds) normal

/-- **The propositions of a scope**: the terms of type `prop`, the implications from such a term, the quantifications
over a plain type, and those over a type variable, whose bodies have no term variable of the scope. -/
inductive Formed (environment : Environment) : Nat → List Tp → Tm → Prop where
  | term {d : Nat} {Γ : List Tp} {p : Tm} : Typed environment d Γ p .prop → Formed environment d Γ p
  | imp {d : Nat} {Γ : List Tp} {p q : Tm} : Typed environment d Γ p .prop → Formed environment d Γ q →
      Formed environment d Γ (.imp p q)
  | all {d : Nat} {Γ : List Tp} {p : Tm} {a : Tp} : a.plainWellFormed d = true →
      Formed environment d (a :: Γ) p → Formed environment d Γ (.all a p)
  | typeAll {d : Nat} {Γ : List Tp} {p : Tm} : Formed environment (d + 1) [] p → Formed environment d Γ (.typeAll p)

namespace Formed

variable {environment : Environment} {d : Nat} {Γ Δ : List Tp} {p : Tm} {a : Tp}

/-- What the checker accepts as a proposition is one, when its polymorphic parts are closed. -/
theorem ofChecked (closed : Protected p) (checked : checkProposition environment d Γ p = true) :
    Formed environment d Γ p := by
  induction p generalizing d Γ with
  | typeAll b ih => exact .typeAll (ih closed.2 (by simpa only [checkProposition] using checked))
  | _ => exact .term (.ofInfer closed (by simpa [checkProposition] using checked))

theorem inScope (formed : Formed environment d Γ p) : Scoped Γ.length p := by
  induction formed with
  | term typed => exact typed.inScope
  | imp typed _ ih => exact ⟨typed.inScope, ih⟩
  | all _ _ ih => exact ih
  | typeAll _ ih => exact SourceScopeInvariant.scoped_mono ih (Nat.zero_le _)

theorem closedParts (formed : Formed environment d Γ p) : Protected p := by
  induction formed with
  | term typed => exact typed.closedParts
  | imp typed _ ih => exact ⟨typed.closedParts, ih⟩
  | all _ _ ih => exact ih
  | typeAll inner ih => exact ⟨inner.inScope, ih⟩

theorem consequent {q : Tm} (formed : Formed environment d Γ (.imp p q)) : Formed environment d Γ q := by
  cases formed with
  | term typed => cases typed with | imp _ typed => exact .term typed
  | imp _ formed => exact formed

theorem quantified (formed : Formed environment d Γ (.all a p)) :
    a.plainWellFormed d = true ∧ Formed environment d (a :: Γ) p := by
  cases formed with
  | term typed => cases typed with | all plain typed => exact ⟨plain, .term typed⟩
  | all plain formed => exact ⟨plain, formed⟩

theorem typeBody (formed : Formed environment d Γ (.typeAll p)) : Formed environment (d + 1) [] p := by
  cases formed with
  | term typed => cases typed
  | typeAll formed => exact formed

theorem extend (formed : Formed environment d Γ p) {e : Nat} (le : d ≤ e) (more : List Tp) :
    Formed environment e (Γ ++ more) p := by
  induction formed generalizing e more with
  | term typed => exact .term (typed.extend le more)
  | imp typed _ ih => exact .imp (typed.extend le more) (ih le more)
  | all plain _ ih => exact .all (Tp.plainWellFormed_mono plain le) (ih le more)
  | typeAll _ ih => exact .typeAll (ih (Nat.succ_le_succ le) [])

theorem shift {more : List Tp} (formed : Formed environment d (Δ ++ Γ) p) :
    Formed environment d (Δ ++ (more ++ Γ)) (Tm.shift Δ.length more.length p) := by
  generalize same : Δ ++ Γ = scope at formed
  induction formed generalizing Δ with
  | term typed => subst same; exact .term typed.shift
  | imp typed _ ih => subst same; exact .imp typed.shift (ih rfl)
  | all plain _ ih => exact .all plain (ih (Δ := _ :: Δ) (by simp [same]))
  | typeAll inner _ =>
    simp only [Tm.shift, SourceScopeInvariant.shift_eq inner.inScope Δ.length more.length (Nat.zero_le _)]
    exact .typeAll inner

theorem instantiate {r : Tm} (inserted : Typed environment d Γ r a) (formed : Formed environment d (Δ ++ a :: Γ) p) :
    Formed environment d (Δ ++ Γ) (Tm.instantiateAt Δ.length r p) := by
  generalize same : Δ ++ a :: Γ = scope at formed
  induction formed generalizing Δ with
  | term typed => subst same; exact .term (inserted.instantiate typed)
  | imp typed _ ih => subst same; exact .imp (inserted.instantiate typed) (ih inserted rfl)
  | all plain _ ih => exact .all plain (ih inserted (Δ := _ :: Δ) (by simp [same]))
  | typeAll inner _ =>
    simp only [Tm.instantiateAt,
      SourceScopeInvariant.instantiate_eq inner.inScope Δ.length (Tm.typeShift 0 1 r) (Nat.zero_le _)]
    exact .typeAll inner

theorem typeInstantiate (declared : Declared environment) (formed : Formed environment (d + 1) Γ p) {r : Tp} {k : Nat}
    (plain : r.plainWellFormed (d - k) = true) (le : k ≤ d) :
    Formed environment d (Γ.map (Tp.instantiateAt k r)) (Tm.typeInstantiateAt k r p) := by
  generalize same : d + 1 = e at formed
  induction formed generalizing d k with
  | term typed => subst same; exact .term (typed.typeInstantiate declared plain le)
  | imp typed _ ih => subst same; exact .imp (typed.typeInstantiate declared plain le) (ih plain le rfl)
  | all formed _ ih =>
    subst same
    exact .all (Tp.plainWellFormed_instantiateAt formed plain le) (ih plain le rfl)
  | typeAll _ ih =>
    subst same
    exact .typeAll (ih (d := d + 1) (k := k + 1) (by rwa [Nat.add_sub_add_right]) (Nat.succ_le_succ le) rfl)

theorem pass (declared : Declared environment) (formed : Formed environment d Γ p) :
    Formed environment d Γ (Tm.normalizeOne p).1 := by
  induction formed with
  | term typed => exact .term (typed.pass declared)
  | imp typed _ ih => exact .imp (typed.pass declared) ih
  | all plain _ ih => exact .all plain ih
  | typeAll _ ih => exact .typeAll ih

theorem unfolded (declared : Declared environment) {fuel : Nat} {s : Tm} (formed : Formed environment d Γ p)
    (unfolds : deltaNormalize environment fuel p = some s) : Formed environment d Γ s := by
  induction formed generalizing s with
  | term typed => exact .term (typed.unfolded declared fuel unfolds)
  | imp typed _ ih =>
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, first, _, second, rfl⟩ := unfolds
    exact .imp (typed.unfolded declared fuel first) (ih second)
  | all plain _ ih =>
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .all plain (ih inner)
  | typeAll _ ih =>
    simp [deltaNormalize, Option.bind_eq_some_iff] at unfolds
    obtain ⟨_, inner, rfl⟩ := unfolds
    exact .typeAll (ih inner)

/-- **Normalization keeps propositions.** -/
theorem normalized (declared : Declared environment) {fuel : Nat} {s : Tm} (formed : Formed environment d Γ p)
    (normal : normalize environment fuel p = some s) : Formed environment d Γ s := by
  obtain ⟨_, unfolds, normal⟩ := Option.bind_eq_some_iff.mp normal
  exact normalize_keeps (P := Formed environment d Γ) (fun _ formed => formed.pass declared)
    (formed.unfolded declared unfolds) normal

end Formed

/-- The typing is what the definition reads as the type of a term. -/
theorem typed_iff {environment : Environment} {Γ : Context} {t : Tm} {a : Tp} :
    Typed environment Γ.typeDepth Γ.terms t a ↔ typeOf environment Γ t = some a :=
  ⟨fun typed => typeOf_eq_some.mpr ⟨typed.closedParts, by simpa using typed.infer []⟩,
    fun typed => .ofInfer (typeOf_eq_some.mp typed).1 (typeOf_eq_some.mp typed).2⟩

/-- What an environment stores is typed: the types of its names are closed, its definitions have them, and what it
knows are propositions. -/
structure WellTyped (environment : Environment) : Prop extends Declared environment where
  known : ∀ (h : Name) (p : Tm), environment.lookupKnown? h = some p → Formed environment 0 [] p

/-- **Every derivable proposition is a proposition of its context**, when its hypotheses are and what the environment
stores is typed. -/
theorem derivable_formed {environment : Environment} {fuel : Nat} (stored : WellTyped environment)
    {judgment : Judgment} (derivation : Derives (Rule environment fuel) judgment)
    (hypotheses : ∀ p ∈ judgment.context.hypotheses,
      Formed environment judgment.context.typeDepth judgment.context.terms p) :
    Formed environment judgment.context.typeDepth judgment.context.terms judgment.proposition := by
  revert hypotheses
  refine derivation.least (fun judgment =>
    (∀ p ∈ judgment.context.hypotheses, Formed environment judgment.context.typeDepth judgment.context.terms p) →
      Formed environment judgment.context.typeDepth judgment.context.terms judgment.proposition) ?_
  intro premises judgment rule ih formed
  cases rule with
  | hyp found => exact formed _ (List.mem_of_getElem? found)
  | known found normal =>
    exact ((stored.known _ _ found).extend (Nat.zero_le _) _).normalized stored.toDeclared normal
  | termApp typed unfolds normal =>
    exact (Formed.instantiate (Δ := []) ((typed_iff.mpr typed).unfolded stored.toDeclared _ unfolds)
      (ih _ List.mem_cons_self formed).quantified.2).normalized stored.toDeclared normal
  | proofApp => exact (ih _ List.mem_cons_self formed).consequent
  | termLam plain =>
    refine .all plain (ih _ List.mem_cons_self fun p member => ?_)
    obtain ⟨q, inside, rfl⟩ := List.mem_map.mp member
    exact Formed.shift (Δ := []) (more := [_]) (formed q inside)
  | proofLam typed normal =>
    have antecedent := (typed_iff.mpr typed).normalized stored.toDeclared normal
    refine .imp antecedent (ih _ List.mem_cons_self fun p member => ?_)
    rcases List.mem_cons.mp member with rfl | inside
    · exact .term antecedent
    · exact formed p inside
  | typeApp plain =>
    exact ((ih _ List.mem_cons_self formed).typeBody.typeInstantiate stored.toDeclared (k := 0) plain
      (Nat.zero_le _)).extend (Nat.le_refl _) _
  | typeLam => exact .typeAll (ih _ (List.mem_singleton.mpr rfl) (by simp [Context.typeBinder]))

theorem sideConditions.payload {typeDepth : Nat} {proof : Pf} (met : sideConditions typeDepth proof = true) :
    SourceScopeInvariant.ProofPayload proof := by
  induction proof generalizing typeDepth with
  | gpa | hyp | known => trivial
  | termApp _ _ ih =>
    simp only [sideConditions, Bool.and_eq_true, decide_eq_true_eq] at met
    exact ⟨ih met.2, met.1⟩
  | proofApp _ _ one two =>
    simp only [sideConditions, Bool.and_eq_true] at met
    exact ⟨one met.1, two met.2⟩
  | proofLam _ _ ih =>
    simp only [sideConditions, Bool.and_eq_true, decide_eq_true_eq] at met
    exact ⟨met.1, ih met.2⟩
  | typeApp _ _ ih =>
    simp only [sideConditions, Bool.and_eq_true] at met
    exact ih met.2
  | termLam _ _ ih | typeLam _ ih => exact ih met

/-- **The reference implementation agrees.** Its algorithm (`PublicationProofRefinement.infer`) leaves a term alone
below a type binder, where the checker substitutes, and contracts by its own tests. From the proofs that meet the side
conditions it infers the closed theorems of this logic, and no others. -/
theorem derivable_iff_reference {environment : Environment} {fuel : Nat} (stored : WellTyped environment) (p : Tm) :
    Derives (Rule environment fuel) ⟨⟨0, [], []⟩, p⟩ ↔ ∃ proof, sideConditions 0 proof = true ∧
      PublicationProofRefinement.infer environment fuel 0 [] [] proof = some p := by
  have definitions : SourceScopeInvariant.Definitions environment := fun _ _ _ found defined => by
    have typed := stored.definitions _ _ _ found defined
    exact ⟨typed.inScope, typed.closedParts⟩
  have known : SourceScopeInvariant.Known environment := fun _ _ found =>
    ⟨(stored.known _ _ found).inScope, (stored.known _ _ found).closedParts⟩
  rw [derives_iff_proposition]
  refine exists_congr fun proof => ?_
  by_cases met : sideConditions 0 proof = true
  · rw [PublicationProofRefinement.closed_infer_agrees definitions known fuel (sideConditions.payload met)]
    simp [proposition?, infers, met]
  · simp [proposition?, met]

/-! ## Controls -/

namespace Controls

open Value
open Megalodon.Controls (emptyContext identityProposition identityProof normalize_empty)
open MathdataProofFormation (ordinary predicateIdentityBody predicateIdentityProof predicate_identity_specialized
  prefixKnownEnvironment)

/-- `λ p : Prop. λ h : p. h`, as an expression with binders. -/
def identity : Pattern :=
  .apply "TermLam" [.apply "Prop" [], .lambda none
    (.apply "ProofLam" [.apply "Local" [.bvar 0], .lambda none (.apply "Hyp" [.bvar 0])])]

theorem identity_written : writeProof [] identityProof = some identity := rfl

/-- What the clauses leave of the question about it: an expression over the operations. -/
def identityAnswer : Pattern :=
  .apply "Generalize" [.apply "Plain" [.apply "Prop" []], .lambda (some "x")
    (.apply "CheckType" [.apply "Prop" [], .apply "Lookup" [.bvar 0],
      .apply "Discharge" [.apply "Local" [.bvar 0], .lambda (some "x") (.apply "Assumption" [.bvar 0])]])]

/-- **The clauses lead there**, one step for each of the four formers, also under the binders. -/
theorem identity_run : Run performing (.apply "prove" [identity]) identityAnswer where
  steps := by
    refine .head (clause_step 16 0 (by decide) (fun
      | "a" => .apply "Prop" []
      | _ => .apply "ProofLam" [.apply "Local" [.bvar 0], .lambda none (.apply "Hyp" [.bvar 0])])
      (by decide +kernel)) ?_
    refine .head (.argument "Generalize" [_] [] (.under _
      (clause_step 15 1 (by decide) (fun
        | "t" => .apply "Local" [.bvar 0]
        | _ => .apply "Hyp" [.bvar 0]) (by decide +kernel)))) ?_
    refine .head (.argument "Generalize" [_] [] (.under _ (.argument "CheckType" [_] [_]
      (clause_step 0 1 (by decide) (fun _ => .bvar 0) (by decide +kernel))))) ?_
    exact .single (.argument "Generalize" [_] [] (.under _ (.argument "CheckType" [_, _] []
      (.argument "Discharge" [_] [] (.under _
        (clause_step 10 2 (by decide) (fun _ => .bvar 0) (by decide +kernel)))))))
  plain := rfl
  performed := by decide

/-- The operations compute the answer: `∀ p, p → p`. -/
theorem identity_computed :
    (value (host {} 2) identityAnswer).states ⟨emptyContext, identityProposition⟩ := by
  simp [states, value, identityAnswer, eval, evalList, host, operation, nullary, unary, binary, ternary, Value.index,
    level?, indexOf, size, fresh, emptyContext, identityProposition, Context.termBinder, Context.proofBinder,
    Tp.plainWellFormed, normalize_empty, Tm.normalize, Tm.normalizeOne]

/-- A runtime with the operations alone: a question or a proof former has no value in it. -/
def operationsOnly : FiniteModel Value :=
  { host {} 2 with
    operation := fun name values => if name ∈ performing then operation {} 2 name values else .undefined }

/-- **The operations are enough.** This runtime does not satisfy the definition, and it computes the theorem
of the identity from the run. -/
theorem operations_suffice :
    ¬ Satisfies operationsOnly definition ∧
      (value operationsOnly identityAnswer).states ⟨emptyContext, identityProposition⟩ := by
  constructor
  · intro satisfies
    have member : definition.rewrites[8] ∈ definition.rewrites := List.getElem_mem (by decide)
    have wrong := satisfies _ member fun _ _ => .undefined
    rw [question_of_aligned (aligned_clause member), answer_of_aligned (aligned_clause member)] at wrong
    change Value.undefined = Value.type _ at wrong
    cases wrong
  · refine (runtime_run (environment := {}) (fuel := 2) (runtime := operationsOnly) (relation := Eq) (bound := Eq)
      (names := performing) (reported := fun value p => value.states ⟨emptyContext, p⟩) identity_written
      identity_run ?_ (fun _ _ same _ => same ▸ .rfl) identityProposition).mpr ⟨rfl, ?_⟩
    · exact {
        junk := rfl
        operation := fun name inside xs ys same => by
          rw [List.forall₂_eq_eq_eq] at same
          simp [operationsOnly, host, inside, same]
        introduced := id
        lam := fun agree => congrArg Value.bound (funext fun x => agree _ _ rfl)
        lamMulti := fun _ => rfl
        collectionUnit := fun _ => rfl
        collectionJoin := fun _ _ _ _ _ _ _ => rfl }
    · simp [identityProof, identityProposition, inferProof, inferTerm, normalize_empty, Tp.plainWellFormed,
        Tm.normalize, Tm.normalizeOne]

/-- So it is obtained by asking the definition, from nothing. -/
theorem identity_obtained :
    Obtained (host {} 2) definition states (fun _ => False) ⟨emptyContext, identityProposition⟩ :=
  (obtained_iff {} 2 _).mpr ⟨identityProof, by
    simp [proposition?, sideConditions, Protected, infers, identityProof, identityProposition, emptyContext, inferProof,
      inferTerm, normalize_empty, Tp.plainWellFormed, Tm.normalize, Tm.normalizeOne]⟩

/-- A variable of another kind is no hypothesis: `λ p : Prop. λ h : p. p` proves nothing. -/
theorem term_variable_refused (environment : Environment) (fuel : Nat) (judgment : Judgment) :
    ¬ (value (host environment fuel) (.apply "prove" [.apply "TermLam" [.apply "Prop" [], .lambda none
      (.apply "ProofLam" [.apply "Local" [.bvar 0], .lambda none (.apply "Hyp" [.bvar 1])])]])).states judgment := by
  simp [states, value, eval, evalList, host, operation, nullary, unary, binary, Value.index, level?, fresh]

/-- A hypothesis proves nothing outside its scope. -/
theorem escaped_hypothesis_refused (environment : Environment) (fuel : Nat) {level : Nat} {Γ : Context}
    (outside : Γ.hypotheses.length ≤ level) (p : Tm) :
    ¬ (question (host environment fuel) definition.rewrites[10]
      (named [("x", .var ⟨.hypothesis, level⟩)])).states ⟨Γ, p⟩ := by
  rw [question_of_aligned (aligned_clause (List.getElem_mem (by decide)))]
  change ¬ (unary environment fuel "Hyp" (.var ⟨.hypothesis, level⟩)).states ⟨Γ, p⟩
  simp [states, unary, Value.index, level?, indexOf, size, Nat.not_lt.mpr outside]

/-- Implication introduction without the check that its hypothesis is a proposition. -/
def unchecked : RewriteRule :=
  { definition.rewrites[15] with
    right := .apply "Discharge" [.fvar "t", .lambda (some "x") (.apply "prove" [.fvar "b"])]
    bindings := none }

theorem unchecked_refused (environment : Environment) (fuel : Nat) :
    ¬ Satisfies (host environment fuel) { definition with rewrites := [unchecked] } := by
  intro satisfies
  have same := satisfies unchecked List.mem_cons_self
    (named [("t", .term fun _ => some (.db 0)), ("b", .proved fun _ => some (.db 0))])
  rw [question_of_aligned (by decide +kernel), answer_of_aligned (by decide +kernel)] at same
  have wrong := congrArg (fun value => value.proved? emptyContext) same
  have normal : normalize environment fuel (.db 0) = some (.db 0) := by
    cases fuel <;> simp [MathdataKernel.normalize, deltaNormalize, Tm.normalize, Tm.normalizeOne]
  replace wrong : (none : Option Tm) = do return .imp (← normalize environment fuel (.db 0)) (.db 0) := wrong
  simp [normal] at wrong

/-- Implication elimination without the comparison. -/
def uncompared : RewriteRule :=
  { definition.rewrites[14] with right := .apply "Consequent" [.apply "Head" [.apply "prove" [.fvar "p"]]] }

theorem uncompared_refused (environment : Environment) (fuel : Nat) :
    ¬ Satisfies (host environment fuel) { definition with rewrites := [uncompared] } := by
  intro satisfies
  have same := satisfies uncompared List.mem_cons_self
    (named [("p", .proved fun _ => some (.imp (.db 0) (.db 1)))])
  rw [question_of_aligned (by decide +kernel), answer_of_aligned (by decide +kernel)] at same
  have wrong := congrArg (fun value => value.proved? emptyContext) same
  replace wrong : (none : Option Tm) = some (.db 1) := wrong
  cases wrong

/-- Type abstraction without the condition that the term has no free term variables. -/
def unscoped : RewriteRule :=
  { definition.rewrites[8] with
    right := .apply "Polymorphic" [.lambda (some "a") (.apply "infer" [.fvar "b"])]
    bindings := none }

theorem unscoped_refused (environment : Environment) (fuel : Nat) :
    ¬ Satisfies (host environment fuel) { definition with rewrites := [unscoped] } := by
  intro satisfies
  have same := satisfies unscoped List.mem_cons_self (named [("b", .term fun _ => some (.db 0))])
  rw [question_of_aligned (by decide +kernel), answer_of_aligned (by decide +kernel)] at same
  have wrong := congrArg (fun value => value.type? ⟨0, [.prop], []⟩) same
  replace wrong : (none : Option Tp) = some (.all .prop) := wrong
  cases wrong

theorem empty_stored : WellTyped {} where
  primitives _ _ found := by simp at found
  types _ _ found := by simp [Environment.lookupTerm?, lookupTermList?] at found
  definitions _ _ _ found := by simp [Environment.lookupTerm?, lookupTermList?] at found
  known _ _ found := by simp [Environment.lookupKnown?, lookupKnownList?] at found

/-- What the definition proves in the empty context is a proposition. -/
theorem obtained_formed {fuel : Nat} {p : Tm}
    (obtained : Obtained (host {} fuel) definition states (fun _ => False) ⟨emptyContext, p⟩) : Formed {} 0 [] p :=
  derivable_formed empty_stored ((derives_iff _ _).mpr (((checks {} fuel).obtained_iff _).mp obtained))
    (by simp [emptyContext])

/-- **The condition on type arguments separates the two logics.** Applied to a type variable that the context does not
have, the identity of predicates proves a proposition of no context. The definition refuses every proof of it. -/
theorem type_argument_separates :
    (Megalodon.signature {} 8).Provable ⟨emptyContext, Tm.typeInstantiate (.var 0) predicateIdentityBody⟩ ∧
      ∀ fuel, ¬ Obtained (host {} fuel) definition states (fun _ => False)
        ⟨emptyContext, Tm.typeInstantiate (.var 0) predicateIdentityBody⟩ := by
  refine ⟨(Megalodon.provable_iff {} 8 _).mpr
    ⟨.typeApp predicateIdentityProof (.var 0), proves_of_infer (predicate_identity_specialized (.var 0))⟩, ?_⟩
  intro fuel obtained
  exact absurd (obtained_formed obtained).quantified.1 (by decide)

/-- `∀ x : a → prop, x y → x y`, for the term variable `y` next outside. -/
def loop (a : Tp) : Tm :=
  .all (.arr a .prop) (.imp (.app (.db 0) (.db 1)) (.app (.db 0) (.db 1)))

/-- `(λ q : prop. Λ β. q) (loop α)`, applied to `prop`, for the type variable `α` next outside. It computes to
`loop α`. -/
def detour : Tm := .typeApp (.app (.lam .prop (.typeLam (.db 0))) (loop (.var 0))) .prop

/-- `Λ α. λ y : α.` the identity of propositions at `t`. -/
def identityBelow (t : Tm) : Pf := .typeLam (.termLam (.var 0) (.termApp identityProof t))

/-- `Π α. ∀ y : α, loop α → loop α`. -/
def reached : Tm := .typeAll (.all (.var 0) (.imp (loop (.var 0)) (loop (.var 0))))

/-- **The condition on polymorphic terms refuses a proof that the checker accepts**, because the body of `Λ β. q` has
the free term variable `q`. With what the term computes to in its place the proof meets the condition, and it proves
the same proposition. -/
theorem term_scope_refused :
    infers {} 4 (identityBelow detour) emptyContext = some reached ∧
      proposition? {} 4 (identityBelow detour) emptyContext = none ∧
        proposition? {} 4 (identityBelow (loop (.var 0))) emptyContext = some reached := by
  have accepted : ∀ t ∈ [detour, loop (.var 0)], infers {} 4 (identityBelow t) emptyContext = some reached := by
    simp [infers, identityBelow, detour, reached, loop, identityProof, emptyContext, inferProof, inferTerm,
      normalize_empty, deltaNormalize, Tp.plainWellFormed, Tp.shift, Tp.instantiate, Tp.instantiateAt, Tm.normalize,
      Tm.normalizeOne, Tm.instantiate, Tm.instantiateAt, Tm.shift, Tm.typeShift, Tm.typeInstantiate,
      Tm.typeInstantiateAt]
  exact ⟨accepted _ (.head _), ite_eq_right (by decide),
    (ite_eq_left (by decide)).trans (accepted _ (.tail _ (.head _)))⟩

/-- **A type prefix can stand behind a premise**, where a stored theorem is cited under a hypothesis. The checker's own
test of a proposition accepts a prefix in front only. -/
theorem cited_prefix :
    Derives (Rule prefixKnownEnvironment 8) ⟨emptyContext, .imp ordinary (.typeAll predicateIdentityBody)⟩ ∧
      Formed prefixKnownEnvironment 0 [] (.imp ordinary (.typeAll predicateIdentityBody)) ∧
      checkProposition prefixKnownEnvironment 0 [] (.imp ordinary (.typeAll predicateIdentityBody)) = false := by
  refine ⟨(derives_iff_proposition _).mpr ⟨.proofLam ordinary (.known "predicate-identity"), ?_⟩,
    .imp (.ofInfer (by decide) (by decide)) (.ofChecked (by decide) (by decide)), by decide⟩
  simp [proposition?, sideConditions, infers, emptyContext, prefixKnownEnvironment, ordinary, predicateIdentityBody,
    Protected, inferProof, inferTerm, MathdataKernel.normalize, deltaNormalize, Tm.normalize, Tm.normalizeOne,
    Environment.lookupKnown?, lookupKnownList?, Tp.plainWellFormed]

end Controls

end MegalodonProofs

end Mettapedia.Logic.TierZero.Certification.Systems
