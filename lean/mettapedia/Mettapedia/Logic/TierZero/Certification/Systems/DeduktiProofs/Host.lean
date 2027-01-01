module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Generation
import all Init.Data.Repr

/-!
# The definition of Dedukti's typing, and its host

The module `DeduktiProofs` extends the logic of the module `DeduktiLogic` with one question, `derive(t)`, and one
clause for each former of its terms (`definition`).

The values are read in contexts (`Value`): an expression is a term in each context that has its variables, and a
typing is a set of types in each context. So nothing is renumbered when a term moves under a binder: a bound variable
is its position in the context, and its index is counted when the term is read (`variableAt`). What is found in a
context, such as the domain of a product, is read in a longer one by weakening (`weakened`).

The host over a signature takes the typing judgment of the library for `derive`, and `Equal A` gives `A` and
the well-formed types equal to it. **It satisfies every clause** (`host_satisfies`), for every signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF (Term)
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup lift subst0)
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo)
open ProofLanguage

section Source

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#judgment_module_file "../../../../../../../../metta/gslt/module/DeduktiLogic.module"

#module_file "../../../../../../../../metta/gslt/module/DeduktiProofs.module"

end Source

namespace DeduktiProofs

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% DeduktiProofs.language.toOption

theorem definition_loaded : DeduktiProofs.language.toOption = some definition := by decide +kernel

/-! ## Values -/

/-- What a binder of the definition introduces: a position in the context, an expression, a family of expressions
over one more variable, or a universe. -/
inductive Introduced where
  | position (place : ℕ)
  | expression (read : Ctx → Option Term)
  | family (read : Ctx → Option Term)
  | sort (s : LF.Srt)

/-- The values of the definition. An expression is a term in each context that has its variables, and a typing is a
set of types in each context. A literal is an atom, and so is every other expression without arguments; what it
stands for is decided where it is used. -/
inductive Value where
  | undefined
  | atom (label : String)
  | position (place : ℕ)
  | sort (s : LF.Srt)
  | expression (read : Ctx → Option Term)
  | family (read : Ctx → Option Term)
  | typing (read : Ctx → Set Term)
  | bound (body : Introduced → Value)

def Introduced.value : Introduced → Value
  | .position place => .position place
  | .expression read => .expression read
  | .family read => .family read
  | .sort s => .sort s

namespace Value

/-! Each operation reads its arguments at their sorts, and has no result where an argument is of another sort. -/

/-- A position or an index: a numeral is one. -/
def index? : Value → Option ℕ
  | position place => some place
  | atom label => label.toNat?
  | _ => none

def text? : Value → Option String
  | atom label => some label
  | _ => none

def sort? : Value → Option LF.Srt
  | sort s => some s
  | atom "Type" => some .type
  | atom "Kind" => some .kind
  | _ => none

def expression? : Value → Ctx → Option Term
  | expression read, Γ => read Γ
  | _, _ => none

def family? : Value → Ctx → Option Term
  | family read, Γ => read Γ
  | _, _ => none

/-- The types that a typing gives in a context. -/
def types : Value → Ctx → Set Term
  | typing read, Γ => read Γ
  | _, _ => ∅

/-- The body of a binder at what the binder introduces. -/
def opened : Value → Introduced → Value
  | bound body, given => body given
  | _, _ => undefined

@[simp] theorem expression?_expression (read : Ctx → Option Term) (Γ : Ctx) :
    (expression read).expression? Γ = read Γ := rfl

@[simp] theorem expression?_undefined (Γ : Ctx) : undefined.expression? Γ = none := rfl

@[simp] theorem family?_family (read : Ctx → Option Term) (Γ : Ctx) : (family read).family? Γ = read Γ := rfl

@[simp] theorem types_typing (read : Ctx → Set Term) (Γ : Ctx) : (typing read).types Γ = read Γ := rfl

@[simp] theorem opened_bound (body : Introduced → Value) (given : Introduced) :
    (bound body).opened given = body given := rfl

end Value

/-! ## Reading in a context -/

/-- The index of the variable at a position: the number of hypotheses after it. -/
def indexAt? (Γ : Ctx) (place : ℕ) : Option ℕ :=
  if place < Γ.length then some (Γ.length - 1 - place) else none

/-- The variable at a position, in each context that has it. -/
def variableAt (place : ℕ) (Γ : Ctx) : Option Term := (indexAt? Γ place).map .var

/-- The variable at the last position is the innermost one. -/
@[simp] theorem variableAt_last (A : Term) (Γ : Ctx) : variableAt Γ.length (A :: Γ) = some (.var 0) := by
  simp [variableAt, indexAt?]

theorem lift_none (t : Term) : ∀ cutoff, lift 0 cutoff t = t := by
  induction t with
  | var i => intro cutoff; simp [lift]
  | srt | con => intro _; rfl
  | pi A B ih ih' | lam A B ih ih' | app A B ih ih' => intro cutoff; simp [lift, ih, ih']

/-- A term found in a context of `size` hypotheses, in the contexts that extend it. -/
def weakened (size : ℕ) (A : Term) (Γ : Ctx) : Option Term := some (lift (Γ.length - size) 0 A)

/-- A family found there, whose own variable stays in place. -/
def weakenedFamily (size : ℕ) (B : Term) (Γ : Ctx) : Option Term := some (lift (Γ.length - size) 1 B)

@[simp] theorem weakened_here (A : Term) (Γ : Ctx) : weakened Γ.length A Γ = some A := by
  simp [weakened, lift_none]

@[simp] theorem weakenedFamily_here (B : Term) (Γ : Ctx) : weakenedFamily Γ.length B Γ = some B := by
  simp [weakenedFamily, lift_none]

/-! ## Operations -/

section Operations

variable (Θ : Theory)

def unary (name : String) (x : Value) : Value :=
  match name with
  | "Sort" => .expression fun _ => x.sort?.map .srt
  | "Local" => x.index?.elim .undefined fun place => .expression (variableAt place)
  | "Constant" => x.text?.elim .undefined fun c => .expression fun _ => some (.con c)
  | "LocalType" => x.index?.elim .undefined fun place => .expression fun Γ => (indexAt? Γ place).bind (ctxLookup Γ)
  | "ConstantType" => x.text?.elim .undefined fun c => .expression fun _ => Θ.constType c
  | "derive" => .typing fun Γ => {A | ∃ t, x.expression? Γ = some t ∧ A ∈ typings Θ Γ t}
  | "Equal" => .typing fun Γ => {C | ∃ A, x.expression? Γ = some A ∧ C ∈ equals Θ Γ A}
  | "Typed" => .typing fun Γ => {A | A ∈ x.types Γ ∧ ∃ s, .srt s ∈ typings Θ Γ A}
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  | "App" => .expression fun Γ => do return .app (← x.expression? Γ) (← y.expression? Γ)
  | "Lam" => .expression fun Γ => do
      let A ← x.expression? Γ
      return .lam A (← (y.opened (.expression (variableAt Γ.length))).expression? (A :: Γ))
  | "Pi" => .expression fun Γ => do
      let A ← x.expression? Γ
      return .pi A (← (y.opened (.expression (variableAt Γ.length))).expression? (A :: Γ))
  | "Instantiate" => .expression fun Γ => do return subst0 (← y.expression? Γ) (← x.family? Γ)
  | "AsPi" => .typing fun Γ => {C | ∃ A B, .pi A B ∈ x.types Γ ∧
      C ∈ ((y.opened (.expression (weakened Γ.length A))).opened (.family (weakenedFamily Γ.length B))).types Γ}
  | _ => .undefined

def ternary (name : String) (x y z : Value) : Value :=
  match name with
  | "Check" => .typing fun Γ => {C | ∃ A, y.expression? Γ = some A ∧ A ∈ x.types Γ ∧ C ∈ z.types Γ}
  | "Under" => .typing fun Γ => {C | ∃ A, x.expression? Γ = some A ∧
      ∃ B ∈ (y.opened (.position Γ.length)).types (A :: Γ),
        C ∈ (z.opened (.family (weakenedFamily Γ.length B))).types Γ}
  | "UnderUniverse" => .typing fun Γ => {C | ∃ A, x.expression? Γ = some A ∧
      ∃ s, .srt s ∈ (y.opened (.position Γ.length)).types (A :: Γ) ∧ C ∈ (z.opened (.sort s)).types Γ}
  | _ => .undefined

def operation (name : String) : List Value → Value
  | [] => .atom name
  | [x] => unary Θ name x
  | [x, y] => binary name x y
  | [x, y, z] => ternary name x y z
  | _ => .undefined

/-- **The host over a signature.** -/
def host : FiniteModel Value where
  junk := .undefined
  lam body := .bound fun given => body given.value
  collectionUnit _ := .undefined
  collectionJoin _ _ _ := .undefined
  operation := operation Θ

end Operations

/-- Two typings are equal when they give the same types in every context. -/
theorem typing_congr {first second : Ctx → Set Term} (same : ∀ Γ A, A ∈ first Γ ↔ A ∈ second Γ) :
    Value.typing first = .typing second :=
  congrArg Value.typing (funext fun Γ => Set.ext (same Γ))

/-- The product over a family that was found in the context. -/
theorem read_pi (x : Value) (B : Term) (Γ : Ctx) :
    (binary "Pi" x (.bound fun y => binary "Instantiate" (.family (weakenedFamily Γ.length B)) y.value)).expression? Γ =
      (x.expression? Γ).map fun A => .pi A B := by
  have opened := Mettapedia.GSLT.Dedukti.subst0_var_lift B
  cases found : x.expression? Γ <;> simp_all [binary, Introduced.value, weakenedFamily]

/-! ## Every clause holds -/

/-- **Dedukti's typing satisfies the definition**, for every signature. -/
theorem host_satisfies (Θ : Theory) : Satisfies (host Θ) definition := by
  intro clause member operands
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  -- Variable
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine typing_congr fun Γ C => ?_
    simp only [eval, evalList, host, operation, unary]
    cases (operands "x" []).index? with
    | none => simp
    | some place =>
      simp only [Option.elim_some, Value.expression?_expression, variableAt]
      cases indexAt? Γ place with
      | none => simp
      | some i => simp [typings_var]
  -- Declared
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine typing_congr fun Γ C => ?_
    simp only [eval, evalList, host, operation, unary]
    cases (operands "c" []).text? with
    | none => simp
    | some c => simp [typings_con]
  -- TypeInKind
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine typing_congr fun Γ C => ?_
    simp [eval, evalList, host, operation, unary, Value.sort?, typings_type]
  -- Apply
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine typing_congr fun Γ C => ?_
    simp only [eval, evalList, host, operation, unary, binary, ternary, List.getD_cons_zero, List.getD_cons_succ,
      Introduced.value, Value.opened_bound, Value.types_typing, Value.expression?_expression, Value.family?_family,
      weakened_here, weakenedFamily_here]
    cases (operands "f" []).expression? Γ with
    | none => simp
    | some f =>
      cases (operands "a" []).expression? Γ with
      | none => simp
      | some a => simp [typings_app]
  -- Abstract
  · change Value.typing (fun Γ => {C | ∃ e, (do
          let A ← (operands "A" []).expression? Γ
          return Term.lam A (← (operands "t" [.expression (variableAt Γ.length)]).expression? (A :: Γ))) = some e ∧
          C ∈ typings Θ Γ e}) =
        .typing (fun Γ => {C | ∃ U, some (Term.srt .type) = some U ∧
          U ∈ (unary Θ "derive" (operands "A" [])).types Γ ∧ C ∈ (ternary "Under" (operands "A" [])
            (.bound fun x => unary Θ "Typed" (unary Θ "derive" (operands "t" [unary Θ "Local" x.value])))
            (.bound fun B => unary Θ "Equal" (binary "Pi" (operands "A" [])
              (.bound fun x => binary "Instantiate" B.value x.value)))).types Γ})
    refine typing_congr fun Γ C => ?_
    change _ ↔ ∃ U, _ ∧ (∃ A, _ ∧ U ∈ typings Θ Γ A) ∧ ∃ A, (operands "A" []).expression? Γ = some A ∧
      ∃ B, ((∃ t, (operands "t" [.expression (variableAt Γ.length)]).expression? (A :: Γ) = some t ∧
          B ∈ typings Θ (A :: Γ) t) ∧ ∃ s, .srt s ∈ typings Θ (A :: Γ) B) ∧
        ∃ P, (binary "Pi" (operands "A" []) (.bound fun x =>
          binary "Instantiate" (.family (weakenedFamily Γ.length B)) x.value)).expression? Γ = some P ∧
            C ∈ equals Θ Γ P
    simp only [read_pi]
    cases (operands "A" []).expression? Γ with
    | none => simp
    | some A =>
      cases body : (operands "t" [.expression (variableAt Γ.length)]).expression? (A :: Γ) with
      | none => simp [body]
      | some t => simp [body, typings_lam]
  -- Quantify
  · change Value.typing (fun Γ => {C | ∃ e, (do
          let A ← (operands "A" []).expression? Γ
          return Term.pi A (← (operands "B" [.expression (variableAt Γ.length)]).expression? (A :: Γ))) = some e ∧
          C ∈ typings Θ Γ e}) =
        .typing (fun Γ => {C | ∃ U, some (Term.srt .type) = some U ∧
          U ∈ (unary Θ "derive" (operands "A" [])).types Γ ∧ C ∈ (ternary "UnderUniverse" (operands "A" [])
            (.bound fun x => unary Θ "derive" (operands "B" [unary Θ "Local" x.value]))
            (.bound fun s => unary Θ "Equal" (unary Θ "Sort" s.value))).types Γ})
    refine typing_congr fun Γ C => ?_
    change _ ↔ ∃ U, _ ∧ (∃ A, _ ∧ U ∈ typings Θ Γ A) ∧ ∃ A, (operands "A" []).expression? Γ = some A ∧
      ∃ s, (∃ B, (operands "B" [.expression (variableAt Γ.length)]).expression? (A :: Γ) = some B ∧
          .srt s ∈ typings Θ (A :: Γ) B) ∧ ∃ P, some (Term.srt s) = some P ∧ C ∈ equals Θ Γ P
    cases (operands "A" []).expression? Γ with
    | none => simp
    | some A =>
      cases body : (operands "B" [.expression (variableAt Γ.length)]).expression? (A :: Γ) with
      | none => simp [body]
      | some B => simp [body, typings_pi]

end DeduktiProofs

end Mettapedia.Logic.TierZero.Certification.Systems
