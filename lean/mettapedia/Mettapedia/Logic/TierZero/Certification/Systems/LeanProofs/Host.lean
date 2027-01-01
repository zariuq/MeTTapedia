module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Generation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public import Std.Data.String.ToNat
meta import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource

/-!
# The definition of Lean's typing, and its host over lean4lean

The module `LeanProofs` extends the logic of the module `LeanLogic` with one question, `derive(t)`, and one
clause for each former of Lean's terms (`definition`). The logic that it extends is the one that
`LeanLogicSource` reads.

The values are read in contexts (`Value`): an expression is a term of lean4lean in each context that has its
variables, and a typing is the set of types that it gives in each context. So nothing is renumbered when a term moves
under a binder: a bound variable is its position in the context, and its index is counted when the term is read
(`variableAt`). What is found in a context, such as the domain of a function type, is read in a longer one by
weakening (`weakened`).

The operations have one meaning each, which is their name's (`unary`, `binary`, `ternary`), over any type theory for
these terms (`TypeTheory`): its constants, its well-formed contexts, the types that it takes for equal, and its
judgment. A typing speaks of well-formed contexts only (`claim`). Such a host satisfies every clause as soon as the
formers of terms generate the judgment (`TypeTheory.Generated.model_satisfies`).

The host over an environment of lean4lean takes all of this from lean4lean's theory (`theory`, `host`): the answer to
`derive` is its typing judgment, and `Type a` gives `a` and every type convertible with it. **It satisfies every
clause** (`host_satisfies`), because the generation lemmas of `Generation` are what is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Lean4Lean
open ProofLanguage

section Source

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../../../metta/gslt/module/LeanProofs.module"

end Source

namespace LeanProofs

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% LeanProofs.language.toOption

theorem definition_loaded : LeanProofs.language.toOption = some definition := by decide +kernel

/-! ## Values -/

/-- What a binder of the definition introduces: a position in the context, an expression, a family of expressions
over one more variable, or a level. -/
inductive Introduced where
  | position (place : ℕ)
  | expression (read : List VExpr → Option VExpr)
  | family (read : List VExpr → Option VExpr)
  | level (u : VLevel)

/-- The values of the definition. An expression is a term of Lean in each context that has its variables, and a typing
is a set of types in each context. A literal is an atom, and so is every other expression without arguments; what it
stands for is decided where it is used. -/
inductive Value where
  | undefined
  | atom (label : String)
  | position (place : ℕ)
  | level (u : VLevel)
  | levels (us : List VLevel)
  | name (c : Name)
  | expression (read : List VExpr → Option VExpr)
  | family (read : List VExpr → Option VExpr)
  | scheme (constant : VConstant)
  | typing (read : List VExpr → Set VExpr)
  | bound (body : Introduced → Value)

def Introduced.value : Introduced → Value
  | .position place => .position place
  | .expression read => .expression read
  | .family read => .family read
  | .level u => .level u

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

def name? : Value → Option Name
  | name c => some c
  | atom "lean:anonymous" => some .anonymous
  | _ => none

/-- A level over `U` parameters. -/
def level? (U : ℕ) : Value → Option VLevel
  | level u => if u.WF U then some u else none
  | atom "lean:zero" => some .zero
  | _ => none

def levels? (U : ℕ) : Value → Option (List VLevel)
  | levels us => if ∀ u ∈ us, u.WF U then some us else none
  | _ => none

def expression? : Value → List VExpr → Option VExpr
  | expression read, Γ => read Γ
  | _, _ => none

def family? : Value → List VExpr → Option VExpr
  | family read, Γ => read Γ
  | _, _ => none

def scheme? : Value → Option VConstant
  | scheme constant => some constant
  | _ => none

/-- The types that a typing gives in a context. -/
def types : Value → List VExpr → Set VExpr
  | typing read, Γ => read Γ
  | _, _ => ∅

/-- The body of a binder at what the binder introduces. -/
def opened : Value → Introduced → Value
  | bound body, given => body given
  | _, _ => undefined

/-- The result of an operation that does not have one for all arguments. -/
def ofOption : Option Value → Value
  | some value => value
  | none => undefined

@[simp] theorem expression?_expression (read : List VExpr → Option VExpr) (Γ : List VExpr) :
    (expression read).expression? Γ = read Γ := rfl

@[simp] theorem expression?_undefined (Γ : List VExpr) : undefined.expression? Γ = none := rfl

@[simp] theorem family?_family (read : List VExpr → Option VExpr) (Γ : List VExpr) :
    (family read).family? Γ = read Γ := rfl

@[simp] theorem scheme?_scheme (constant : VConstant) : (scheme constant).scheme? = some constant := rfl

@[simp] theorem scheme?_undefined : undefined.scheme? = none := rfl

@[simp] theorem opened_bound (body : Introduced → Value) (given : Introduced) :
    (bound body).opened given = body given := rfl

@[simp] theorem ofOption_some (value : Value) : ofOption (some value) = value := rfl

@[simp] theorem ofOption_none : ofOption none = undefined := rfl

theorem inScope_of_level? {U : ℕ} {x : Value} {u : VLevel} (found : x.level? U = some u) : u.WF U := by
  unfold level? at found
  split at found
  next v =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
    exact found.2 ▸ found.1
  next =>
    cases found
    exact trivial
  next => cases found

theorem level?_level {U : ℕ} {u : VLevel} (inScope : u.WF U) : (level u).level? U = some u := by
  simp [level?, inScope]

theorem inScope_of_levels? {U : ℕ} {x : Value} {us : List VLevel} (found : x.levels? U = some us) :
    ∀ u ∈ us, u.WF U := by
  unfold levels? at found
  split at found
  next vs =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
    exact found.2 ▸ found.1
  next => cases found

theorem levels?_levels {U : ℕ} {us : List VLevel} (inScope : ∀ u ∈ us, u.WF U) : (levels us).levels? U = some us := by
  simp only [levels?, ite_eq_left inScope]

end Value

/-! ## Reading in a context -/

/-- The index of the variable at a position: the number of hypotheses after it. -/
def indexAt? (Γ : List VExpr) (place : ℕ) : Option ℕ :=
  if place < Γ.length then some (Γ.length - 1 - place) else none

/-- The variable at a position, in each context that has it. -/
def variableAt (place : ℕ) (Γ : List VExpr) : Option VExpr := (indexAt? Γ place).map .bvar

/-- The variable at the last position is the innermost one. -/
@[simp] theorem variableAt_last (A : VExpr) (Γ : List VExpr) : variableAt Γ.length (A :: Γ) = some (.bvar 0) := by
  simp [variableAt, indexAt?]

/-- A term found in a context of `size` hypotheses, in the contexts that extend it. -/
def weakened (size : ℕ) (A : VExpr) (Γ : List VExpr) : Option VExpr := some (A.liftN (Γ.length - size))

/-- A family found there, whose own variable stays in place. -/
def weakenedFamily (size : ℕ) (B : VExpr) (Γ : List VExpr) : Option VExpr := some (B.liftN (Γ.length - size) 1)

@[simp] theorem weakened_here (A : VExpr) (Γ : List VExpr) : weakened Γ.length A Γ = some A := by
  simp [weakened]

@[simp] theorem weakenedFamily_here (B : VExpr) (Γ : List VExpr) : weakenedFamily Γ.length B Γ = some B := by
  simp [weakenedFamily]

/-- Under one more hypothesis, a family at the innermost variable is the family itself. -/
@[simp] theorem weakenedFamily_opened (A B : VExpr) (Γ : List VExpr) :
    (weakenedFamily Γ.length B (A :: Γ)).map (·.inst (.bvar 0)) = some B := by
  simp [weakenedFamily, VExpr.inst_liftN_bvar]

/-! ## Operations -/

/-- **A type theory for the terms of lean4lean**: its constants, the number of its universe parameters, its well-formed
contexts, the types that it takes for equal to a type, and the types that it gives to a term. -/
structure TypeTheory where
  constants : Name → Option VConstant
  parameters : ℕ
  wellFormed : List VExpr → Prop
  equalTypes : List VExpr → VExpr → Set VExpr
  typing : List VExpr → VExpr → Set VExpr

namespace TypeTheory

open Value

variable (T : TypeTheory)

/-- **A typing**: the types that it gives in each well-formed context. It says nothing about other contexts. -/
def claim (gives : List VExpr → VExpr → Prop) : Value := .typing fun Γ => {A | T.wellFormed Γ → gives Γ A}

def unary (name : String) (x : Value) : Value :=
  match name with
  | "lean:succ" => ofOption do return .level (.succ (← x.level? T.parameters))
  | "lean:param" => ofOption do return .level (.param (← x.index?))
  | "lean:sort" => .expression fun _ => do return .sort (← x.level? T.parameters)
  | "Local" => ofOption do return .expression (variableAt (← x.index?))
  | "LocalType" => ofOption do
      let place ← x.index?
      return .expression fun Γ => do declared? Γ (← indexAt? Γ place)
  | "TypeScheme" => ofOption do return .scheme (← T.constants (← x.name?))
  | "Type" => T.claim fun Γ B => ∃ A, x.expression? Γ = some A ∧ B ∈ T.equalTypes Γ A
  | "derive" => T.claim fun Γ A => ∃ e, x.expression? Γ = some e ∧ A ∈ T.typing Γ e
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  | "lean:max" => ofOption do return .level (.max (← x.level? T.parameters) (← y.level? T.parameters))
  | "lean:imax" => ofOption do return .level (.imax (← x.level? T.parameters) (← y.level? T.parameters))
  | "lean:str" => ofOption do return .name (.str (← x.name?) (← y.text?))
  | "lean:num" => ofOption do return .name (.num (← x.name?) (← y.index?))
  | "lean:const" => .expression fun _ => do return .const (← x.name?) (← y.levels? T.parameters)
  | "lean:app" => .expression fun Γ => do return .app (← x.expression? Γ) (← y.expression? Γ)
  | "lean:lam" => .expression fun Γ => do
      let A ← x.expression? Γ
      return .lam A (← (y.opened (.expression (variableAt Γ.length))).expression? (A :: Γ))
  | "lean:pi" => .expression fun Γ => do
      let A ← x.expression? Γ
      return .forallE A (← (y.opened (.expression (variableAt Γ.length))).expression? (A :: Γ))
  | "AtLevels" => .expression fun _ => do
      let constant ← x.scheme?
      let us ← y.levels? T.parameters
      if us.length = constant.uvars then some (constant.type.instL us) else none
  | "Instantiate" => .expression fun Γ => do return (← x.family? Γ).inst (← y.expression? Γ)
  | "AsSort" => T.claim fun Γ B => ∃ u, .sort u ∈ x.types Γ ∧ B ∈ (y.opened (.level u)).types Γ
  | "AsPi" => T.claim fun Γ C => ∃ A B, .forallE A B ∈ x.types Γ ∧
      C ∈ ((y.opened (.expression (weakened Γ.length A))).opened (.family (weakenedFamily Γ.length B))).types Γ
  | _ => .undefined

def ternary (name : String) (x y z : Value) : Value :=
  match name with
  | "Check" => T.claim fun Γ B => ∃ A, y.expression? Γ = some A ∧ A ∈ x.types Γ ∧ B ∈ z.types Γ
  | "Under" => T.claim fun Γ C => ∃ A, x.expression? Γ = some A ∧
      ∃ B ∈ (y.opened (.position Γ.length)).types (A :: Γ),
        C ∈ (z.opened (.family (weakenedFamily Γ.length B))).types Γ
  | "UnderSort" => T.claim fun Γ C => ∃ A, x.expression? Γ = some A ∧
      ∃ v, .sort v ∈ (y.opened (.position Γ.length)).types (A :: Γ) ∧ C ∈ (z.opened (.level v)).types Γ
  | _ => .undefined

def operation (name : String) : List Value → Value
  | [] => .atom name
  | [x] => T.unary name x
  | [x, y] => T.binary name x y
  | [x, y, z] => T.ternary name x y z
  | _ => .undefined

/-- **The host over a type theory.** The empty vector of levels is one, and so is a level before one. -/
def model : FiniteModel Value where
  junk := .undefined
  lam body := .bound fun given => body given.value
  collectionUnit
    | .vec => .levels []
    | _ => .undefined
  collectionJoin
    | .vec, first, rest => ofOption do return .levels ((← first.level? T.parameters) :: (← rest.levels? T.parameters))
    | _, _, _ => .undefined
  operation := T.operation

variable {T}

/-- Two typings are equal when they give the same types in every well-formed context. -/
theorem claim_congr {first second : List VExpr → VExpr → Prop}
    (same : ∀ Γ, T.wellFormed Γ → ∀ A, first Γ A ↔ second Γ A) : T.claim first = T.claim second := by
  simp only [claim, Value.typing.injEq]
  funext Γ
  ext A
  exact forall_congr' fun formed => same Γ formed A

theorem mem_claim {gives : List VExpr → VExpr → Prop} {Γ : List VExpr} (formed : T.wellFormed Γ) {A : VExpr} :
    A ∈ (T.claim gives).types Γ ↔ gives Γ A :=
  forall_prop_of_true formed

/-! What each typing gives in a well-formed context. -/

section Meaning

variable {Γ : List VExpr} (formed : T.wellFormed Γ) {x y z : Value} {C : VExpr}
include formed

theorem mem_derive : C ∈ (T.unary "derive" x).types Γ ↔ ∃ e, x.expression? Γ = some e ∧ C ∈ T.typing Γ e :=
  mem_claim formed

theorem mem_type : C ∈ (T.unary "Type" x).types Γ ↔ ∃ A, x.expression? Γ = some A ∧ C ∈ T.equalTypes Γ A :=
  mem_claim formed

theorem mem_asSort : C ∈ (T.binary "AsSort" x y).types Γ ↔
    ∃ u, .sort u ∈ x.types Γ ∧ C ∈ (y.opened (.level u)).types Γ :=
  mem_claim formed

theorem mem_asPi : C ∈ (T.binary "AsPi" x y).types Γ ↔ ∃ A B, .forallE A B ∈ x.types Γ ∧
    C ∈ ((y.opened (.expression (weakened Γ.length A))).opened (.family (weakenedFamily Γ.length B))).types Γ :=
  mem_claim formed

theorem mem_check : C ∈ (T.ternary "Check" x y z).types Γ ↔
    ∃ A, y.expression? Γ = some A ∧ A ∈ x.types Γ ∧ C ∈ z.types Γ :=
  mem_claim formed

theorem mem_under : C ∈ (T.ternary "Under" x y z).types Γ ↔ ∃ A, x.expression? Γ = some A ∧
    ∃ B ∈ (y.opened (.position Γ.length)).types (A :: Γ),
      C ∈ (z.opened (.family (weakenedFamily Γ.length B))).types Γ :=
  mem_claim formed

theorem mem_underSort : C ∈ (T.ternary "UnderSort" x y z).types Γ ↔ ∃ A, x.expression? Γ = some A ∧
    ∃ v, .sort v ∈ (y.opened (.position Γ.length)).types (A :: Γ) ∧ C ∈ (z.opened (.level v)).types Γ :=
  mem_claim formed

end Meaning

/-- The function type over a family that was found in the context. -/
theorem read_pi (x : Value) (B : VExpr) (Γ : List VExpr) :
    (T.binary "lean:pi" x (.bound fun y =>
      T.binary "Instantiate" (.family (weakenedFamily Γ.length B)) y.value)).expression? Γ =
        (x.expression? Γ).map fun A => .forallE A B := by
  cases found : x.expression? Γ <;> simp [binary, found, Introduced.value, weakenedFamily, VExpr.inst_liftN_bvar]

/-- The sort of a function type, over levels that are in scope. -/
theorem read_imax {u v : VLevel} (first : u.WF T.parameters) (second : v.WF T.parameters) (Γ : List VExpr) :
    (T.unary "lean:sort" (T.binary "lean:imax" (.level u) (.level v))).expression? Γ = some (.sort (.imax u v)) := by
  simp [unary, binary, level?_level first, level?_level second,
    level?_level (show VLevel.WF T.parameters (.imax u v) from ⟨first, second⟩)]

/-! ## Every clause holds -/

/-- **A judgment that the formers of terms generate.** In a well-formed context, the types of a term are the types equal
to the one that its former gives, over types of its parts that have the right form. The sort that a type has is over the
parameters, and the type extends the context. -/
structure Generated (T : TypeTheory) : Prop where
  level : ∀ {Γ e u}, T.wellFormed Γ → .sort u ∈ T.typing Γ e → u.WF T.parameters
  extended : ∀ {Γ A u}, T.wellFormed Γ → .sort u ∈ T.typing Γ A → T.wellFormed (A :: Γ)
  bvar : ∀ {Γ i C}, T.wellFormed Γ →
    (C ∈ T.typing Γ (.bvar i) ↔ ∃ A, declared? Γ i = some A ∧ C ∈ T.equalTypes Γ A)
  sort : ∀ {Γ u C}, T.wellFormed Γ →
    (C ∈ T.typing Γ (.sort u) ↔ u.WF T.parameters ∧ C ∈ T.equalTypes Γ (.sort (.succ u)))
  const : ∀ {Γ c us C}, T.wellFormed Γ → (C ∈ T.typing Γ (.const c us) ↔
    ∃ constant, T.constants c = some constant ∧ (∀ u ∈ us, u.WF T.parameters) ∧ us.length = constant.uvars ∧
      C ∈ T.equalTypes Γ (constant.type.instL us))
  app : ∀ {Γ f x C}, T.wellFormed Γ → (C ∈ T.typing Γ (.app f x) ↔
    ∃ A B, .forallE A B ∈ T.typing Γ f ∧ A ∈ T.typing Γ x ∧ C ∈ T.equalTypes Γ (B.inst x))
  lam : ∀ {Γ A b C}, T.wellFormed Γ → (C ∈ T.typing Γ (.lam A b) ↔
    ∃ u B, .sort u ∈ T.typing Γ A ∧ B ∈ T.typing (A :: Γ) b ∧ C ∈ T.equalTypes Γ (.forallE A B))
  forallE : ∀ {Γ A b C}, T.wellFormed Γ → (C ∈ T.typing Γ (.forallE A b) ↔
    ∃ u v, .sort u ∈ T.typing Γ A ∧ .sort v ∈ T.typing (A :: Γ) b ∧ C ∈ T.equalTypes Γ (.sort (.imax u v)))

/-- **The host over a type theory satisfies the definition**, when the formers generate its judgment. -/
theorem Generated.model_satisfies (generated : T.Generated) : Satisfies T.model definition := by
  intro clause member operands
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  -- Variable
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine claim_congr fun Γ formed C => ?_
    simp only [eval, evalList, model, operation, unary]
    cases (operands "x" []).index? with
    | none => simp
    | some place =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, ofOption_some, expression?_expression,
        variableAt]
      cases indexAt? Γ place with
      | none => simp
      | some i => simp [generated.bvar formed]
  -- Universe
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine claim_congr fun Γ formed C => ?_
    simp only [eval, evalList, model, operation, unary]
    cases found : (operands "u" []).level? T.parameters with
    | none => simp [level?]
    | some u =>
      have inScope : u.WF T.parameters := inScope_of_level? found
      simp [level?_level (show VLevel.WF T.parameters (.succ u) from inScope), generated.sort formed, inScope]
  -- Constant
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine claim_congr fun Γ formed C => ?_
    simp only [eval, evalList, model, operation, unary, binary]
    cases (operands "c" []).name? with
    | none => simp
    | some c =>
      cases found : (operands "ls" []).levels? T.parameters with
      | none => simp
      | some us =>
        have inScope : ∀ u ∈ us, u.WF T.parameters := inScope_of_levels? found
        cases declares : T.constants c with
        | none => simp [generated.const formed, declares]
        | some constant =>
          by_cases length : us.length = constant.uvars <;>
            simp [generated.const formed, declares, length, eq_true inScope]
  -- Application
  · rw [question_of_closed (by decide +kernel), answer_of_closed (by decide +kernel)]
    refine claim_congr fun Γ formed C => ?_
    simp only [eval, evalList, model, operation, unary, binary, ternary, List.getD_cons_zero, List.getD_cons_succ,
      Introduced.value, opened_bound, mem_claim formed, expression?_expression, family?_family, weakened_here,
      weakenedFamily_here]
    cases (operands "f" []).expression? Γ with
    | none => simp
    | some f =>
      cases (operands "x" []).expression? Γ with
      | none => simp
      | some x => simp [generated.app formed]
  -- Abstraction
  · change T.claim (fun Γ C => ∃ e, (do
          let A ← (operands "a" []).expression? Γ
          return VExpr.lam A (← (operands "b" [.expression (variableAt Γ.length)]).expression? (A :: Γ))) = some e ∧
          C ∈ T.typing Γ e) =
        T.claim (fun Γ C => ∃ u, .sort u ∈ (T.unary "derive" (operands "a" [])).types Γ ∧
          C ∈ (T.ternary "Under" (operands "a" []) (.bound fun x =>
              T.unary "derive" (operands "b" [T.unary "Local" x.value]))
            (.bound fun c => T.unary "Type" (T.binary "lean:pi" (operands "a" [])
              (.bound fun x => T.binary "Instantiate" c.value x.value)))).types Γ)
    refine claim_congr fun Γ formed C => ?_
    simp only [mem_derive formed, mem_under formed, mem_type formed, opened_bound]
    change _ ↔ ∃ u, _ ∧ ∃ A, _ ∧ ∃ B ∈ (T.unary "derive"
      (operands "b" [.expression (variableAt Γ.length)])).types (A :: Γ), ∃ P, (T.binary "lean:pi" _
        (.bound fun x => T.binary "Instantiate" (.family (weakenedFamily Γ.length B)) x.value)).expression? Γ =
          some P ∧ _
    simp only [read_pi]
    cases (operands "a" []).expression? Γ with
    | none => simp
    | some A =>
      constructor
      · rintro ⟨_, read, typed⟩
        obtain ⟨b, body, rfl⟩ := by simpa [Option.bind_eq_some_iff] using read
        obtain ⟨u, B, domain, inner, equal⟩ := (generated.lam formed).mp typed
        exact ⟨u, ⟨A, rfl, domain⟩, A, rfl, B,
          (mem_derive (generated.extended formed domain)).mpr ⟨b, body, inner⟩, _, rfl, equal⟩
      · rintro ⟨u, ⟨_, ⟨⟩, domain⟩, _, ⟨⟩, B, inner, _, ⟨⟩, equal⟩
        obtain ⟨b, body, inner⟩ := (mem_derive (generated.extended formed domain)).mp inner
        exact ⟨.lam A b, by simp [body], (generated.lam formed).mpr ⟨u, B, domain, inner, equal⟩⟩
  -- Product
  · change T.claim (fun Γ C => ∃ e, (do
          let A ← (operands "a" []).expression? Γ
          return VExpr.forallE A (← (operands "b" [.expression (variableAt Γ.length)]).expression? (A :: Γ))) =
            some e ∧ C ∈ T.typing Γ e) =
        T.claim (fun Γ C => ∃ u, .sort u ∈ (T.unary "derive" (operands "a" [])).types Γ ∧
          C ∈ (T.ternary "UnderSort" (operands "a" []) (.bound fun x =>
              T.unary "derive" (operands "b" [T.unary "Local" x.value]))
            (.bound fun v => T.unary "Type" (T.unary "lean:sort"
              (T.binary "lean:imax" (.level u) v.value)))).types Γ)
    refine claim_congr fun Γ formed C => ?_
    simp only [mem_derive formed, mem_underSort formed, mem_type formed, opened_bound]
    change _ ↔ ∃ u, _ ∧ ∃ A, _ ∧ ∃ v, .sort v ∈ (T.unary "derive"
      (operands "b" [.expression (variableAt Γ.length)])).types (A :: Γ) ∧ ∃ P, (T.unary "lean:sort"
        (T.binary "lean:imax" (.level u) (.level v))).expression? Γ = some P ∧ _
    cases (operands "a" []).expression? Γ with
    | none => simp
    | some A =>
      constructor
      · rintro ⟨_, read, typed⟩
        obtain ⟨b, body, rfl⟩ := by simpa [Option.bind_eq_some_iff] using read
        obtain ⟨u, v, domain, inner, equal⟩ := (generated.forallE formed).mp typed
        have wider := generated.extended formed domain
        exact ⟨u, ⟨A, rfl, domain⟩, A, rfl, v, (mem_derive wider).mpr ⟨b, body, inner⟩, _,
          read_imax (generated.level formed domain) (generated.level wider inner) Γ, equal⟩
      · rintro ⟨u, ⟨_, ⟨⟩, domain⟩, _, ⟨⟩, v, inner, _, read, equal⟩
        have wider := generated.extended formed domain
        obtain ⟨b, body, inner⟩ := (mem_derive wider).mp inner
        rw [read_imax (generated.level formed domain) (generated.level wider inner) Γ] at read
        cases read
        exact ⟨.forallE A b, by simp [body], (generated.forallE formed).mpr ⟨u, v, domain, inner, equal⟩⟩

end TypeTheory

/-! ## Lean's typing -/

/-- **The type theory of an environment of lean4lean**, with `U` universe parameters. -/
def theory (env : VEnv) (U : ℕ) : TypeTheory where
  constants := env.constants
  parameters := U
  wellFormed Γ := OnCtx Γ (env.IsType U)
  equalTypes Γ A := {B | Convertible env U Γ A B}
  typing Γ e := {A | env.HasType U Γ e A}

/-- **The host over an environment of lean4lean.** -/
def host (env : VEnv) (U : ℕ) : FiniteModel Value := (theory env U).model

/-- The formers of terms generate Lean's typing. -/
theorem theory_generated {env : VEnv} {U : ℕ} (ordered : env.Ordered) : (theory env U).Generated where
  level formed typed := level_inScope ordered formed typed
  extended formed typed := ⟨formed, _, typed⟩
  bvar formed := (variable_iff ordered formed).trans (exists_congr fun _ => and_congr_left' lookup_iff)
  sort formed := sort_iff ordered formed
  const formed := const_iff ordered formed
  app formed := app_iff ordered formed
  lam formed := lam_iff ordered formed
  forallE formed := pi_iff ordered formed

/-- **Lean's typing satisfies the definition.** -/
theorem host_satisfies {env : VEnv} {U : ℕ} (ordered : env.Ordered) : Satisfies (host env U) definition :=
  (theory_generated ordered).model_satisfies

end LeanProofs

end Mettapedia.Logic.TierZero.Certification.Systems
