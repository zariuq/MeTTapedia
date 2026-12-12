module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication

/-!
# Reached callable selection in PeTTa

This is the dispatcher for an already evaluated head and a proper finite
operand vector. It reads the current callability information, not a family of
type declarations selected at translation. Registry arities below count
inputs, not the final result argument. Values in this presentation are finite
terms; an open list spine or a rational term is not encoded as an empty vector
or as completed failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedDispatch

open IntrinsicTypeFacts (TypeTerm)
open MainlineOpenApplication (Phase classifyWith allowedArities)

structure Callable where
  registered : Bool
  inputArities : List Nat
  native : Bool
  predicateAt : Nat → Bool
  retiredAt : Nat → Bool
  operator : Bool

abbrev Registry := String → Callable

/-- The native fallback cannot enter a retired predicate. A recorded
arity supplies its own authority and does not consult retirement. The
operator restriction applies to both routes, at zero or one input. -/
def exact (entry : Callable) (inputs : Nat) : Bool :=
  (entry.inputArities.contains inputs || (entry.native && entry.predicateAt inputs && !entry.retiredAt inputs)) &&
    !(entry.operator && decide (inputs ≤ 1))

def Authorizes (entry : Callable) (inputs : Nat) : Prop :=
  (inputs ∈ entry.inputArities ∨
    entry.native = true ∧ entry.predicateAt inputs = true ∧ entry.retiredAt inputs = false) ∧
  ¬ (entry.operator = true ∧ inputs ≤ 1)

theorem exact_iff (entry : Callable) (inputs : Nat) : exact entry inputs = true ↔ Authorizes entry inputs := by
  cases operator : entry.operator <;> simp [exact, Authorizes, operator, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

inductive Selects (entry : Callable) (inputs : Nat) : Phase → Prop where
  | exact (authorized : Authorizes entry inputs) : Selects entry inputs .saturated
  | incomplete (blocked : ¬ Authorizes entry inputs)
      (openArity : entry.inputArities = [] ∨ ∃ arity ∈ entry.inputArities, inputs ≤ arity) :
      Selects entry inputs .undersaturated
  | excess (blocked : ¬ Authorizes entry inputs) (known : entry.inputArities ≠ [])
      (exceeds : ∀ arity ∈ entry.inputArities, arity < inputs) : Selects entry inputs .overapplied

theorem select_iff (entry : Callable) (inputs : Nat) (phase : Phase) :
    classifyWith (exact entry inputs) entry.inputArities inputs = phase ↔ Selects entry inputs phase := by
  have blocked : exact entry inputs = false ↔ ¬ Authorizes entry inputs := by
    rw [← exact_iff]
    cases exact entry inputs <;> simp
  cases phase with
  | saturated =>
      rw [MainlineOpenApplication.classifyWith_saturated_iff, exact_iff]
      exact ⟨Selects.exact, fun h => by cases h with | exact proof => exact proof⟩
  | undersaturated =>
      rw [MainlineOpenApplication.classifyWith_partial_iff, blocked]
      exact ⟨fun h => .incomplete h.1 h.2, fun h => by cases h with | incomplete no openArity => exact ⟨no, openArity⟩⟩
  | overapplied =>
      rw [MainlineOpenApplication.classifyWith_excess_iff, blocked]
      exact ⟨fun h => .excess h.1 h.2.1 h.2.2, fun h => by cases h with | excess no known exceeds => exact ⟨no, known, exceeds⟩⟩

def symbol? : TypeTerm → Option String
  | .const (.symbol name) => some name
  | _ => none

/-- A private partial is recognized from its carrier, never from an authored
expression headed by the identifier `partial`. Its stored head can itself
be a partial, as with a reached higher-order value. -/
inductive Head where
  | term (value : TypeTerm)
  | captured (base : Head) (bound : List TypeTerm)

def Head.baseSymbol : Head → Option String
  | .term value => symbol? value
  | .captured base _ => base.baseSymbol

inductive Reduct where
  | invoke (symbol : String) (actuals : List TypeTerm)
  | closure (symbol : String) (actuals : List TypeTerm)
  | excess (symbol : String) (allowed : List Nat) («given» : Nat)
  | data (head : TypeTerm) (actuals : List TypeTerm)

def atPhase (entry : Callable) (name : String) (actuals : List TypeTerm) : Phase → Reduct
  | .saturated => .invoke name actuals
  | .undersaturated => .closure name actuals
  | .overapplied => .excess name (allowedArities entry.inputArities) actuals.length

/-- Ordered rule choice for the finite-vector part of `reduce`. A free head
is data, not an enumeration request to the registry. After a partial has
expanded, its captured values are simply part of the operand vector. -/
inductive Reduces (registry : Registry) : Head → List TypeTerm → Reduct → Prop where
  | nonsymbol {value : TypeTerm} (actuals : List TypeTerm) (notSymbol : symbol? value = none) :
      Reduces registry (.term value) actuals (.data value actuals)
  | unregistered {value : TypeTerm} {name : String} (actuals : List TypeTerm)
      (symbol : symbol? value = some name) (notRegistered : (registry name).registered = false) :
      Reduces registry (.term value) actuals (.data value actuals)
  | registered {value : TypeTerm} {name : String} {phase : Phase} (actuals : List TypeTerm)
      (symbol : symbol? value = some name) (registered : (registry name).registered = true)
      (choice : Selects (registry name) actuals.length phase) :
      Reduces registry (.term value) actuals (atPhase (registry name) name actuals phase)
  | captured {base : Head} {bound supplied : List TypeTerm} {result : Reduct}
      (next : Reduces registry base (bound ++ supplied) result) :
      Reduces registry (.captured base bound) supplied result

/-- Terminate by the private head structure, not by spending a call's body
fuel or re-entering an operand expression. -/
def reduce (registry : Registry) : Head → List TypeTerm → Reduct
  | .captured base bound, supplied => reduce registry base (bound ++ supplied)
  | .term value, actuals =>
      match symbol? value with
      | none => .data value actuals
      | some name =>
          let entry := registry name
          if entry.registered then atPhase entry name actuals (classifyWith (exact entry actuals.length) entry.inputArities actuals.length)
          else .data value actuals

theorem Reduces.computed {registry : Registry} {head : Head} {actuals : List TypeTerm} {result : Reduct}
    (source : Reduces registry head actuals result) : reduce registry head actuals = result := by
  induction source with
  | nonsymbol _ no => simp [reduce, no]
  | unregistered _ symbol absent => simp [reduce, symbol, absent]
  | registered actuals symbol present choice => simp [reduce, symbol, present, (select_iff _ actuals.length _).mpr choice]
  | captured _ ih => exact ih

theorem reduce_derives (registry : Registry) (head : Head) (actuals : List TypeTerm) :
    Reduces registry head actuals (reduce registry head actuals) := by
  induction head generalizing actuals with
  | captured base bound ih => exact .captured (ih (bound ++ actuals))
  | term value =>
    cases symbol : symbol? value with
    | none => simpa only [reduce, symbol] using Reduces.nonsymbol (registry := registry) actuals symbol
    | some name =>
      cases registered : (registry name).registered with
      | false => simpa [reduce, symbol, registered] using Reduces.unregistered (registry := registry) actuals symbol registered
      | true => simpa [reduce, symbol, registered] using
          Reduces.registered (registry := registry) actuals symbol registered ((select_iff _ _ _).mp rfl)

theorem reduces_iff (registry : Registry) (head : Head) (actuals : List TypeTerm) (result : Reduct) :
    Reduces registry head actuals result ↔ reduce registry head actuals = result :=
  ⟨Reduces.computed, fun h => h ▸ reduce_derives registry head actuals⟩

/-- One actually reached name suffices to validate a dispatch. Neither a
free head nor the syntactic shape of a stored operand reads the registry. -/
theorem reduce_congr (first second : Registry) (head : Head) (actuals : List TypeTerm)
    (agrees : ∀ name, head.baseSymbol = some name → first name = second name) :
    reduce first head actuals = reduce second head actuals := by
  induction head generalizing actuals with
  | captured _ bound ih => exact ih (bound ++ actuals) agrees
  | term value =>
      cases read : symbol? value with
      | none => simp [reduce, read]
      | some name => simp [reduce, read, agrees name read]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedDispatch
